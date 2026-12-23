(* The command "cyclist qda prove". *)

open Cmdliner
open Ast

(* --stats: where the time went *)
let stats = ref false

(** The options an input file may give (options ...;): those of the group
    LIMITS and --jobs, each with a value. *)
let file_option_names = [ "steps"; "timeout"; "rlimit"; "unroll"; "unroll-warn"; "jobs" ]

(** A word $NAME of the options of an input file: the value of the
    environment variable NAME, split at spaces; nothing if it is not set.
    Only this is expanded (no shell: an input file runs no command). *)
let expand_word w =
  let re = Str.regexp "^\\$\\([A-Za-z_][A-Za-z0-9_]*\\)$" in
  if not (Str.string_match re w 0) then [ w ]
  else
    let name = Str.matched_group 1 w in
    match Sys.getenv_opt name with Some v -> Str.split (Str.regexp "[ \t\n]+") v | None -> []

(* the options of the input file in effect: not given on the command line *)
let file_options_used : string list ref = ref []

(** The command line of cyclist qda prove with the options of its input
    file put before those given: an option given on the command line wins. *)
let with_file_options (argv : string array) =
  match Array.to_list argv with
  | prog :: "qda" :: "prove" :: rest -> (
      match List.find_opt (fun a -> Parse.is_input_file a && Sys.file_exists a) rest with
      | None -> argv
      | Some file ->
          let fail msg = Printf.eprintf "cyclist: %s: options: %s\n" file msg; exit 124 in
          let rec pairs = function
            | [] -> []
            | w :: ws when String.starts_with ~prefix:"--" w -> (
                let w = String.sub w 2 (String.length w - 2) in
                match String.index_opt w '=' with
                | Some k -> (String.sub w 0 k, Some (String.sub w (k + 1) (String.length w - k - 1))) :: pairs ws
                | None -> (
                    if not (List.mem w file_option_names) then fail ("--" ^ w ^ " is not an option of an input file");
                    match ws with v :: ws -> (w, Some v) :: pairs ws | [] -> fail ("--" ^ w ^ " without a value")))
            | w :: _ -> fail ("expected an option, found " ^ w)
          in
          let opts = pairs (List.concat_map expand_word (Parse.file_options file)) in
          List.iter (fun (n, _) -> if not (List.mem n file_option_names) then fail ("--" ^ n ^ " is not an option of an input file")) opts;
          let given n =
            List.exists
              (fun a -> a = "--" ^ n || String.starts_with ~prefix:("--" ^ n ^ "=") a || (n = "jobs" && String.starts_with ~prefix:"-j" a))
              rest
          in
          file_options_used :=
            List.concat_map (fun (n, v) -> ("--" ^ n) :: Option.to_list v) (List.filter (fun (n, _) -> not (given n)) opts);
          Array.of_list ((prog :: "qda" :: "prove" :: !file_options_used) @ rest))
  | _ -> argv

(** Where a proof was stopped, below its result. *)
let print_progress = List.iter (Printf.printf "  %s\n%!")

let print_stats () =
  if !stats then (
    Printf.printf "\n-- statistics\n";
    Printf.printf "%s\n" (Basic_assertions.statistics ());
    Printf.printf "z3: %d calls, %d cache hits, %.1f s\n" !Smt.calls !Smt.cache_hits !Smt.solver_time;
    (* the limits: how often each was hit, and the largest values seen *)
    let hits = List.map (fun k -> (k, Hashtbl.find Smt.hits_total k)) (List.sort compare (List.of_seq (Hashtbl.to_seq_keys Smt.hits_total))) in
    Printf.printf "limits hit: %s\n" (if hits = [] then "none" else String.concat ", " (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n) hits));
    Printf.printf "largest values: %s\n%!"
      (String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "%s %d" k v) (List.sort compare (List.of_seq (Hashtbl.to_seq Smt.maxima))))))

(* ------------------------------------------------------------------------- *)
(* The order of the attempts (doc/qda/strategy.md)                           *)
(* ------------------------------------------------------------------------- *)

(** Q(w) => @w f with the program: as a contract of a loop or recursion
    ([Contract_prover]); then, if it is about iterations, by
    [Iteration_prover], or else as one question to [Symex_prover]
    ([Basic_assertions]). *)
let by_program name (f : form) =
  if !Kernel.prog.procs = [] && !Kernel.prog.externs = [] then None
  else
    (* a variant assertion is about one iteration or call *)
    Proof_helpers.(
      (if Plan.is_variant f then None else Contract_prover.prove name f) |? fun () ->
      if Iteration_prover.has_iterations f then Iteration_prover.prove f else Basic_assertions.question (Lemmas.general f))

(** f for any frame, by logic from the assertions before it or else with the
    program; then => @eps f. *)
let prove_formula name (f : form) =
  let logic = Assertion_prover.by_logic f in
  match Proof_helpers.(logic |? fun () -> by_program name f) with
  | Some d -> Assertion_prover.accept name f ~by_logic:(logic <> None) d
  | None -> None

(** Where the proof is now, for the report of one that is stopped: the most
    frames that symbolic execution entered again per procedure, the limits
    hit, and the goal it was at. *)
let progress () =
  let entered =
    Hashtbl.fold (fun g (n, loop) acc -> (n, (Program.find_proc !Kernel.prog g).name, loop) :: acc) Symex_prover.entered []
    |> List.sort (fun a b -> compare b a)
    |> List.map (fun (n, name, loop) -> Printf.sprintf "%s %s: entered again %d times" (if loop then "loop" else "recursion") name n)
  in
  let goal =
    match !Symex_prover.current with
    | Some s -> [ "goal: " ^ String.concat ", " (List.map string_of_sf (List.filter (fun f -> not (isQ f)) (Seq.FS.elements s.Seq.succ))) ]
    | None -> []
  in
  let hits =
    match List.sort compare (List.of_seq (Hashtbl.to_seq Smt.hits)) with
    | [] -> []
    | l -> [ "limits hit: " ^ String.concat ", " (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n) l) ]
  in
  ("proving: " ^ !Symex_prover.assertion) :: entered @ hits @ goal

type outcome = Proved of Deriv.t | Failed | Timed_out of string list  (** where it was stopped *)

(** What an assertion cost: its time, steps and solver units, and the limits
    it hit (option, times). *)
type cost = { time : float; steps : int; rlimit : int; hit : (string * int) list }

(** The proof of the assertion [g], with itself and the assumptions and
    assertions its by names (no others); [steps], [timeout]: its budget
    (--steps, --timeout). *)
let prove_goal ?steps ?timeout (g : Parse.goal) =
  Hashtbl.reset Smt.hits;
  Hashtbl.reset Symex_prover.entered;
  Symex_prover.assertion := g.gname;
  Symex_prover.current := None;
  Lemmas.only := Some (g.gname :: g.gusing);
  let t0 = Unix.gettimeofday () and s0 = !Smt.steps_count and r0 = !Smt.rlimit_used in
  let o =
    Fun.protect
      ~finally:(fun () -> Lemmas.only := None)
      (fun () ->
        match Smt.with_budget ?secs:timeout steps (fun () -> prove_formula g.gname g.gform) with
        | Some d -> Proved d
        | None -> Failed
        | exception Smt.Timeout -> Timed_out (progress ()))
  in
  (o, { time = Unix.gettimeofday () -. t0; steps = !Smt.steps_count - s0; rlimit = !Smt.rlimit_used - r0; hit = List.of_seq (Hashtbl.to_seq Smt.hits) })

(** The counters of --stats, of a job (to be added to those of the run). *)
type tally = {
  basic : int * int * int * int * float;
  calls : int;
  cache_hits : int;
  solver_time : float;
  hits_total : (string * int) list;
  maxima : (string * int) list;
}

let tally () =
  {
    basic = Basic_assertions.counters ();
    calls = !Smt.calls;
    cache_hits = !Smt.cache_hits;
    solver_time = !Smt.solver_time;
    hits_total = List.of_seq (Hashtbl.to_seq Smt.hits_total);
    maxima = List.of_seq (Hashtbl.to_seq Smt.maxima);
  }

(* what a job counted itself: [t] at its end less [t0] at its start (it
   starts with the counters of the run so far); the largest values stay *)
let since t0 t =
  let h0, m0, a0, f0, s0 = t0.basic and h, m, a, f, s = t.basic in
  let less l0 l = List.filter_map (fun (k, n) -> let d = n - Option.value ~default:0 (List.assoc_opt k l0) in if d > 0 then Some (k, d) else None) l in
  {
    basic = (h - h0, m - m0, a - a0, f - f0, s -. s0);
    calls = t.calls - t0.calls;
    cache_hits = t.cache_hits - t0.cache_hits;
    solver_time = t.solver_time -. t0.solver_time;
    hits_total = less t0.hits_total t.hits_total;
    maxima = t.maxima;
  }

let add_tally t =
  Basic_assertions.add_counters t.basic;
  Smt.calls := !Smt.calls + t.calls;
  Smt.cache_hits := !Smt.cache_hits + t.cache_hits;
  Smt.solver_time := !Smt.solver_time +. t.solver_time;
  List.iter (fun (k, n) -> Hashtbl.replace Smt.hits_total k (n + Option.value ~default:0 (Hashtbl.find_opt Smt.hits_total k))) t.hits_total;
  List.iter (fun (k, v) -> Smt.note_max k v) t.maxima

let run file recursive trace print print_stats_opt smt_dump steps timeout solver_rlimit unroll unroll_warn fatal_warnings jobs =
  Symex_prover.max_iterations := Option.value ~default:max_int unroll;
  (* with a bound, the unrolling is intended: no warning unless asked *)
  Symex_prover.warn_iterations := (match (unroll_warn, unroll) with Some n, _ -> n | None, Some _ -> 0 | None, None -> Symex_prover.warn_default);
  stats := print_stats_opt;
  (* stopped from outside (Ctrl-C, kill, the timeout of a test suite) or by a
     warning (--fatal-warnings): where the proof was *)
  let started = ref false in
  (* the assertions without a result, the one being proved first *)
  let untried = ref (fun () -> []) in
  (* --jobs: the jobs still running are stopped, and their files removed *)
  let stop_jobs = ref (fun () -> ()) in
  let stop code =
    Option.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) !Smt.query_file;
    !stop_jobs ();
    if !started then (
      Printf.printf "%s: ABORTED\n" !Symex_prover.assertion;
      print_progress (progress ());
      (match !untried () with
      | [] | [ _ ] -> ()
      | _ :: rest ->
          Printf.printf "not tried: %s\n(--steps N or --timeout SECONDS ends an assertion and goes on with the next)\n" (String.concat ", " rest));
      print_stats ());
    exit code
  in
  Sys.set_signal Sys.sigint (Sys.Signal_handle (fun _ -> stop 130));
  Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ -> stop 143));
  Warn.fatal := fatal_warnings;
  Warn.abort := (fun () -> stop 3);
  Symex_prover.trace := trace;
  Smt.trace_fail := trace;
  Smt.dump_dir := smt_dump;
  Proof_helpers.trace := trace;
  (try ignore (Derived.check_fixed ())
   with Kernel.Inapplicable msg ->
     Printf.eprintf "a derived rule is not justified: %s\n" msg;
     exit 2);
  let inp =
    try Parse.parse_input_file file
    with Parse.Parse_error msg ->
      Printf.eprintf "cyclist: %s\n" msg;
      exit 124
  in
  Kernel.prog := inp.program;
  Smt.relations := inp.relations;
  Smt.axioms := List.map snd inp.axioms;
  (* what the input file assumes itself, and the files it reads (not what
     they assume or read) *)
  let axioms = List.filter_map (fun (n, _) -> if List.mem n inp.axioms_read then None else Some n) inp.axioms in
  let assumed = List.filter_map (fun (g : Parse.goal) -> if g.gassume && g.gfile = None then Some g.gname else None) inp.goals in
  (* also those of the files read that are not proved here (as in the
     verdict) *)
  if !file_options_used <> [] then Printf.printf "options: %s\n%!" (String.concat " " !file_options_used);
  List.iter (fun n -> Printf.printf "%s: AXIOM\n%!" n) (axioms @ inp.axioms_read);
  List.iter (fun n -> Printf.printf "%s: ASSUMED\n%!" n) (assumed @ inp.assumptions_read);
  (* the files read, relative to the input file *)
  let rel g = if Filename.is_relative g then Filename.concat (Filename.dirname file) g else g in
  let read = List.map (fun g -> (g, rel g)) inp.files_read in
  (* --recursive: the files read are proved first, each by a run of its own
     with the same options *)
  if recursive then
    List.iter
      (fun (g, path) ->
        Printf.printf "-- %s\n%!" g;
        let args = Array.map (fun a -> if a = file then path else a) Sys.argv in
        let pid = Unix.create_process Sys.executable_name args Unix.stdin Unix.stdout Unix.stderr in
        ignore (Unix.waitpid [] pid);
        Printf.printf "-- %s\n%!" file)
      read;
  (* the files read: proved, with the checksum of their present contents *)
  List.iter
    (fun (g, path) ->
      Printf.printf "%s: %s\n%!" g
        (match Parse.not_verified path with None -> "VERIFIED (checksum)" | Some why -> String.uppercase_ascii why))
    read;
  Smt.rlimit := solver_rlimit;
  let n_proved = ref 0 and n_failed = ref 0 and n_timed_out = ref 0 in
  (* the time of an assertion: milliseconds, or seconds from 10 s on *)
  let took t = if t < 10. then Printf.sprintf "%.0f ms" (t *. 1000.) else Printf.sprintf "%.1f s" t in
  (* the cost: the time, with --stats the steps and solver units; for an
     assertion not proved, the limits it hit *)
  let units n = if n >= 1_000_000 then Printf.sprintf "%.1fM" (float_of_int n /. 1e6) else if n >= 1000 then Printf.sprintf "%dk" (n / 1000) else string_of_int n in
  let cost (c : cost) failed =
    let base = took c.time ^ if !stats then Printf.sprintf ", %d steps, rlimit %s" c.steps (units c.rlimit) else "" in
    let hits = List.sort compare (List.map fst c.hit) in
    if failed && hits <> [] then base ^ "; " ^ String.concat " " hits else base
  in
  let reported = ref [] in
  (untried :=
     fun () ->
       let left = List.filter_map (fun (g : Parse.goal) -> if g.gassume || List.mem g.gname !reported then None else Some g.gname) inp.goals in
       let now = !Symex_prover.assertion in
       now :: List.filter (( <> ) now) left);
  (* the result of an assertion: its line, then (--proofs) its derivation
     with the lemmas it uses, or where it was stopped *)
  let line (g : Parse.goal) kind c why =
    reported := g.gname :: !reported;
    match kind with
    | `Proved -> incr n_proved; Printf.printf "%s: PROVED (%s)\n%!" g.gname (cost c false)
    | `Failed -> incr n_failed; Printf.printf "%s: FAILED (%s%s)\n%!" g.gname (cost c true) why
    | `Timed_out -> incr n_timed_out; Printf.printf "%s: TIMEOUT (%s)\n%!" g.gname (cost c false)
  in
  let details (g : Parse.goal) = function
    | Proved d when print ->
        List.iter
          (fun (l : Lemmas.lemma) ->
            match l.origin with
            | Lemmas.Basic d' -> Printf.printf "\n-- lemma %s (basic dependent assertion, symbolic execution):\n%s" l.name (Deriv.to_string d')
            | Lemmas.Cyclic d' -> Printf.printf "\n-- lemma %s (cyclic proof):\n%s" l.name (Deriv.to_string d')
            | Lemmas.Assumed -> Printf.printf "\n-- lemma %s (assumed)\n" l.name)
          (Lemmas.dependencies d);
        Printf.printf "\n-- %s:\n%s\n%!" g.gname (Deriv.to_string d)
    | Timed_out where -> print_progress where
    | _ -> ()
  in
  let kind_of = function Proved _ -> `Proved | Failed -> `Failed | Timed_out _ -> `Timed_out in
  Contract_prover.edges := Plan.rely_edges !Kernel.prog inp.goals;
  (* an assertion counts as proved if its proof is found and the assertions
     of this file that it names count as proved *)
  let local = Hashtbl.create 16 and proved = Hashtbl.create 16 in
  List.iter (fun (g : Parse.goal) -> if not g.gassume then Hashtbl.replace local g.gname ()) inp.goals;
  let counted (g : Parse.goal) kind c =
    match (kind, List.filter (fun n -> Hashtbl.mem local n && not (Hashtbl.mem proved n)) g.gusing) with
    | `Proved, [] -> Hashtbl.replace proved g.gname (); line g `Proved c ""
    | `Proved, ns -> line g `Failed c ("; uses " ^ String.concat ", " ns ^ ", not proved")
    | k, _ -> line g k c ""
  in
  if jobs <= 1 then (
    started := true;
    (* the assertions in the order of the file: each with what it names; one
       not proved is used by its statement by those that name it *)
    List.iter
      (fun (g : Parse.goal) ->
        if g.gassume then Assertion_prover.assume g.gname g.gform
        else
          let o, c = prove_goal ?steps ?timeout g in
          (match o with Proved _ -> () | _ -> if Lemmas.find g.gname = None then Assertion_prover.assume g.gname g.gform);
          counted g (kind_of o) c;
          details g o)
      inp.goals;
    started := false)
  else (
    (* --jobs: each assertion is proved in a process of its own, with what it
       names assumed there (a proof uses what it names by its statement, and
       only earlier ones: no job waits for another). A result is reported as
       soon as its job and those of the assertions it names are done; an
       assertion counts as proved if its proof is found and what it names
       counts as proved. *)
    let goals = Array.of_list inp.goals in
    let asserts = List.filter (fun i -> not goals.(i).Parse.gassume) (List.init (Array.length goals) Fun.id) in
    let running = Hashtbl.create 16 and finished = Hashtbl.create 16 in
    let job i =
      let g = goals.(i) in
      let out = Filename.temp_file "qda-job" ".out" and res = Filename.temp_file "qda-job" ".res" in
      flush_all ();
      match Unix.fork () with
      | 0 ->
          Sys.set_signal Sys.sigint Sys.Signal_default;
          Sys.set_signal Sys.sigterm Sys.Signal_default;
          stop_jobs := (fun () -> ());
          let t0 = tally () in
          let fd = Unix.openfile out [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          Unix.dup2 fd Unix.stdout;
          Unix.close fd;
          for k = 0 to i - 1 do
            if List.mem goals.(k).gname g.gusing then Assertion_prover.assume goals.(k).gname goals.(k).gform
          done;
          started := true;
          let o, c = prove_goal ?steps ?timeout g in
          details g o;
          started := false;
          let oc = open_out_bin res in
          Marshal.to_channel oc (kind_of o, c, since t0 (tally ())) [];
          close_out oc;
          flush_all ();
          Unix._exit 0
      | pid -> Hashtbl.replace running pid (i, out, res)
    in
    let remove fs = List.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) fs in
    let rest = ref asserts and done_ = Hashtbl.create 16 in
    (* the result of the finished job [i]: its line and its output; its exit
       status *)
    let report_one i =
      let g = goals.(i) and out, res, status = Hashtbl.find finished i in
      (match (try let ic = open_in_bin res in Fun.protect ~finally:(fun () -> close_in ic) (fun () -> Some (Marshal.from_channel ic)) with _ -> None) with
      | Some ((kind : [ `Proved | `Failed | `Timed_out ]), (c : cost), (t : tally)) ->
          add_tally t;
          counted g kind c
      | None ->
          (* the job was stopped: by a fatal warning, its output says where;
             by a signal, nothing *)
          (match status with
          | Unix.WEXITED n when n <> 0 -> reported := g.gname :: !reported
          | _ -> line g `Failed { time = 0.; steps = 0; rlimit = 0; hit = [] } "; stopped"));
      let ic = open_in_bin out in
      print_string (In_channel.input_all ic);
      close_in ic;
      flush stdout;
      remove [ out; res ];
      Hashtbl.remove finished i;
      Hashtbl.replace done_ g.gname ();
      status
    in
    (* the run is stopped: what is finished is reported, the jobs running as
       aborted, those not started as not tried *)
    (stop_jobs :=
       fun () ->
         List.iter
           (fun i ->
             if Hashtbl.mem finished i then ignore (report_one i)
             else if Hashtbl.fold (fun _ (k, _, _) b -> b || k = i) running false then Printf.printf "%s: ABORTED\n" goals.(i).Parse.gname)
           asserts;
         if !rest <> [] then Printf.printf "not tried: %s\n" (String.concat ", " (List.map (fun i -> goals.(i).Parse.gname) !rest));
         flush stdout;
         Hashtbl.iter (fun pid (_, out, res) -> (try Unix.kill pid Sys.sigterm with Unix.Unix_error _ -> ()); remove [ out; res ]) running;
         Hashtbl.reset running);
    (* the results that are in and decided: a finished job whose named
       assertions are reported (whether it counts as proved depends on them),
       as soon as that is so *)
    let report_ready () =
      let ready i = List.for_all (fun n -> not (Hashtbl.mem local n) || Hashtbl.mem done_ n) goals.(i).Parse.gusing in
      let continue = ref true in
      while !continue do
        match List.find_opt (fun i -> Hashtbl.mem finished i && ready i) asserts with
        | Some i -> (
            match report_one i with
            | Unix.WEXITED n when n <> 0 ->
                (* a fatal warning in the job: the run stops, as without jobs *)
                !stop_jobs ();
                exit n
            | _ -> ())
        | None -> continue := false
      done
    in
    while !rest <> [] || Hashtbl.length running > 0 do
      while !rest <> [] && Hashtbl.length running < jobs do
        job (List.hd !rest);
        rest := List.tl !rest
      done;
      match Unix.wait () with
      | pid, status -> (
          match Hashtbl.find_opt running pid with
          | Some (i, out, res) ->
              Hashtbl.remove running pid;
              Hashtbl.replace finished i (out, res, status);
              report_ready ()
          | None -> ())
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
    done);
  (* the verdict: every assertion proved, and every file read proved (with
     the checksum of its present contents); the assumptions that are not
     proved: those of the file and of the files read, without the proof
     obligations proved here *)
  let not_verified = List.filter_map (fun (g, path) -> Option.map (fun why -> g ^ ": " ^ why) (Parse.not_verified path)) read in
  (* the counts that are not 0, and what follows them *)
  let counts = List.filter_map (fun (n, w) -> if n > 0 then Some (Printf.sprintf "%d %s" n w) else None)
      [ (!n_proved, "proved"); (!n_failed, "failed"); (!n_timed_out, "timeout") ] in
  let verdict word extra =
    match String.concat ", " counts :: extra |> List.filter (( <> ) "") with
    | [] -> Printf.printf "%s\n%!" word
    | parts -> Printf.printf "%s (%s)\n%!" word (String.concat " | " parts)
  in
  Printf.printf "%s\n" (String.make 20 '-');
  (if not_verified <> [] then verdict "FAILURE" [ String.concat ", " not_verified ]
   else if !n_failed = 0 && !n_timed_out = 0 then (
     (* the assumptions not proved make the result conditional; the axioms
        about uninterpreted relations only say for which relations it
        holds (each list: the first two, the others are listed above) *)
     let open_ax = axioms @ inp.axioms_read and open_as = assumed @ inp.assumptions_read in
     let first2 l = String.concat ", " (if List.length l > 2 then List.filteri (fun i _ -> i < 2) l @ [ "..." ] else l) in
     let extra = (if open_as = [] then [] else [ "assuming: " ^ first2 open_as ]) @ if open_ax = [] then [] else [ "for: " ^ first2 open_ax ] in
     verdict (if open_as = [] then "VERIFIED" else "VERIFIED CONDITIONALLY") extra;
     (* the record that the file is proved *)
     try
       let oc = open_out (Parse.verified_file file) in
       Fun.protect ~finally:(fun () -> close_out oc) (fun () -> output_string oc (Parse.file_sum file ^ "\n"))
     with Sys_error msg -> Warn.report "the proof is not recorded: %s" msg)
   else verdict "FAILURE" []);
  print_stats ()

let cmd =
  let recursive =
    Arg.(
      value & flag
      & info [ "recursive" ]
          ~doc:
            "Prove the files read by $(b,use_proved) first, each by a run of its own with the same options. Without \
             it, a file read must be proved already: its record $(i,FILE).verified, written by a run that verifies \
             it, must have the checksum of its present contents (with its program and the files it reads); \
             otherwise the verdict is $(b,FAILURE).")
  in
  let output = "OUTPUT OPTIONS" and debug = "DEBUGGING OPTIONS" and limits = "LIMITS" in
  let file = Arg.(required & pos 0 (some file) None & info [] ~docv:"FILE" ~doc:"A QDA input file (.qda.md), with the program it names.") in
  let trace = Arg.(value & flag & info [ "trace" ] ~docs:debug ~doc:"Print the search on stderr, also where it fails.") in
  let print_stats_opt =
    Arg.(
      value & flag
      & info [ "stats" ] ~docs:output
          ~doc:
            "Print the steps and solver units of each assertion, and statistics after the results: basic dependent \
             assertions, solver calls, the limits hit and the largest values reached.")
  in
  let fatal_warnings =
    Arg.(
      value & flag
      & info [ "fatal-warnings" ] ~docs:output
          ~doc:
            "Stop at the first warning. The test suite uses it.")
  in
  let smt_dump =
    Arg.(value & opt (some string) None & info [ "smt-dump" ] ~docv:"DIR" ~docs:debug ~doc:"Write every query of the arithmetic oracle to the directory $(docv).")
  in
  let print =
    Arg.(
      value & flag
      & info [ "proofs" ] ~docs:output
          ~doc:"Print the derivation of each proved assertion and every lemma it depends on.")
  in
  let steps =
    Arg.(
      value
      & opt (some int) None
      & info [ "steps" ] ~docv:"N" ~docs:limits
          ~doc:
            "The budget of each assertion in steps of \
             the proof search (a search step, a rule application of the tableau, a step of symbolic execution \
             or of the matching of a member, a solver query): an assertion not proved within it is $(b,TIMEOUT), one whose search \
             ends without a proof $(b,FAILED). Without it, there is no limit.")
  in
  let timeout =
    Arg.(
      value
      & opt (some float) None
      & info [ "timeout" ] ~docv:"SECONDS" ~docs:limits
          ~doc:
            "The time of each assertion, as with $(b,--steps): $(b,TIMEOUT) \
             if not proved within it. Unlike the steps, it depends on the speed of the machine.")
  in
  let solver_rlimit =
    Arg.(
      value
      & opt int Smt.rlimit_default
      & info [ "rlimit" ] ~docv:"N" ~docs:limits
          ~doc:
            "The resource limit of each solver query (Z3's rlimit). Z3 may not end on a query without it; a query that \
             reaches it counts as not proved.")
  in
  let unroll =
    Arg.(
      value
      & opt (some int) None
      & info [ "unroll" ] ~docv:"N" ~docs:limits
          ~doc:
            "The frames that symbolic execution enters again at most (loop iterations and recursive calls), per \
             procedure: an assertion that needs more is $(b,FAILED). Without it, there is no limit, and the proof \
             of an assertion about a loop without a fitting invariant may not end.")
  in
  let unroll_warn =
    Arg.(
      value
      & opt (some int) None
      & info [ "unroll-warn" ] ~docv:"N" ~docs:limits
          ~doc:
            (Printf.sprintf
               "Print a warning on stderr when symbolic execution enters a procedure again for the $(docv)th time, \
                once per assertion and procedure (0: never; default: %d, and 0 with $(b,--unroll)). It does not limit \
                the search." Symex_prover.warn_default))
  in
  let jobs =
    Arg.(
      value
      & opt int 1
      & info [ "jobs"; "j" ] ~docv:"N"
          ~doc:
            "Prove up to $(docv) assertions at a time, each in a process of its own (default: 1). An assertion uses \
             only what it names after $(b,by), by its statement, so no proof waits for another; one counts as proved \
             if what it names does. An input file may give it, also by an environment variable.")
  in
  let man =
    [
      `S Manpage.s_arguments;
      `S Manpage.s_options;
      `S output;
      `P "What is printed besides the results.";
      `S debug;
      `P "The inside of the search, for debugging the prover.";
      `S limits;
      `P "By default only the solver queries are limited: the search for a proof goes on until it finds one, has tried \
          everything, or is stopped (Ctrl-C). A proof that is stopped reports where it was.";
    ]
  in
  Cmd.v
    (Cmd.info "prove"
       ~doc:"Prove the assertions of a QDA input file and print each as PROVED, FAILED or TIMEOUT."
       ~man:
         ([
            `S Manpage.s_description;
            `P "Proves the assertions of $(i,FILE), a QDA input file (.qda.md) with the program it names, by the cyclic \
                proof search with symbolic execution (doc/qda/strategy.md). It lists the axioms and assumptions \
                of the file ($(b,AXIOM), $(b,ASSUMED)), then every assertion: $(b,PROVED), $(b,FAILED) (the search \
                ended without a proof; with the limits it hit) or $(b,TIMEOUT) (not proved \
                within the budget). The options of the group LIMITS can also be given \
                in $(i,FILE) (as $(b,options --steps 220000 --rlimit 1000000;)), and an option given on the \
                command line wins.";
          ]
         @ man))
    Term.(
      const run $ file $ recursive $ trace $ print $ print_stats_opt $ smt_dump $ steps $ timeout $ solver_rlimit $ unroll $ unroll_warn $ fatal_warnings $ jobs)

let rules () =
  List.iter (fun sc -> print_endline (Kernel.string_of_schema sc)) (Derived.check_fixed ())

let rules_cmd =
  Cmd.v
    (Cmd.info "rules" ~doc:"Print the schemas of the derived rules and their derivations from primitive rules.")
    Term.(const rules $ const ())
