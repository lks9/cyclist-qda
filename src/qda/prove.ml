(* The command "cyclist qda prove". *)

open Cmdliner
open Ast

(* --stats: where the time went *)
let stats = ref false

(* --quiet: only the problems and the verdict *)
let quiet = ref false

(** A line that reports no problem: not printed with --quiet. *)
let say fmt = if !quiet then Printf.ifprintf stdout fmt else Printf.printf fmt

(** --silent: nothing on stdout and stderr from now on, only the exit status. *)
let silence () =
  flush_all ();
  let null = Unix.openfile "/dev/null" [ Unix.O_WRONLY ] 0 in
  Unix.dup2 null Unix.stdout;
  Unix.dup2 null Unix.stderr;
  Unix.close null

(** The time of a proof: milliseconds, or seconds from 10 s on. *)
let took t =
  if t < 10. then Printf.sprintf "%.0f ms" (t *. 1000.)
  else Printf.sprintf "%.1f s" t

(** A status line: the outcome in the first six columns (ok, FAIL, or trust for
    an axiom or assumption), then "subject: what (details)", without the empty
    details; only a FAIL line is printed with --quiet. *)
let status outcome subject what details =
  let details = List.filter (( <> ) "") details in
  let word =
    match outcome with `Ok -> "ok" | `Fail -> "FAIL" | `Trust -> "trust"
  in
  (if outcome = `Fail then Printf.printf else say)
    "%-6s%s: %s%s\n%!" word subject what
    (if details = [] then "" else " (" ^ String.concat "; " details ^ ")")

(** The status line of the proof of a file read or linked: whether its record
    (.verified) has the trust version of the prover and the checksum of its
    present contents ([why]: from Parse.not_verified), then [notes]. *)
let proof_line ?(notes = []) name why =
  let word, note =
    match why with None -> ("proof up to date", "used checksum") | Some w -> w
  in
  status (if why = None then `Ok else `Fail) name word (note :: notes)

(** Names in a verdict: the first two, then "..." (all are listed above it). *)
let some_names l =
  String.concat ", "
    (if List.length l > 2 then List.filteri (fun i _ -> i < 2) l @ [ "..." ]
     else l)

(** The verdict between two lines: WORD (part | part ...), without the empty
    parts (also of cyclist qda link). *)
let verdict word parts =
  let line = String.make 20 '-' in
  match List.filter (( <> ) "") parts with
  | [] -> Printf.printf "%s\n%s\n%s\n%!" line word line
  | ps ->
      Printf.printf "%s\n%s (%s)\n%s\n%!" line word (String.concat " | " ps)
        line

(** An error that ends the run: its line, then the verdict that counts it. *)
let error msg =
  Printf.printf "error: %s\n" msg;
  verdict "FAILURE" [ "1 error" ]

(** The options an input file may give (options ...;): those of the group LIMITS
    and --jobs, each with a value. *)
let file_option_names =
  [ "proof-steps"; "timeout"; "rlimit"; "unroll"; "unroll-warn"; "jobs" ]

(** A word $NAME of the options of an input file: the value of the environment
    variable NAME, split at spaces; nothing if it is not set. Only this is
    expanded (no shell: an input file runs no command). *)
let expand_word w =
  let re = Str.regexp "^\\$\\([A-Za-z_][A-Za-z0-9_]*\\)$" in
  if not (Str.string_match re w 0) then [ w ]
  else
    let name = Str.matched_group 1 w in
    match Sys.getenv_opt name with
    | Some v -> Str.split (Str.regexp "[ \t\n]+") v
    | None -> []

(* the options of the input file in effect: not given on the command line *)
let file_options_used : string list ref = ref []

(** The command line of cyclist qda prove with the options of its input file put
    before those given: an option given on the command line wins. *)
let with_file_options (argv : string array) =
  match Array.to_list argv with
  | prog :: "qda" :: "prove" :: rest -> (
      match
        List.find_opt (fun a -> Parse.is_input_file a && Sys.file_exists a) rest
      with
      | None -> argv
      | Some file ->
          let fail msg =
            if List.mem "--silent" rest then silence ();
            error (file ^ ": options: " ^ msg);
            exit 2
          in
          let rec pairs = function
            | [] -> []
            | w :: ws when String.starts_with ~prefix:"--" w -> (
                let w = String.sub w 2 (String.length w - 2) in
                match String.index_opt w '=' with
                | Some k ->
                    ( String.sub w 0 k,
                      Some (String.sub w (k + 1) (String.length w - k - 1)) )
                    :: pairs ws
                | None -> (
                    if not (List.mem w file_option_names) then
                      fail ("--" ^ w ^ " is not an option of an input file");
                    match ws with
                    | v :: ws -> (w, Some v) :: pairs ws
                    | [] -> fail ("--" ^ w ^ " without a value")))
            | w :: _ -> fail ("expected an option, found " ^ w)
          in
          let opts =
            pairs (List.concat_map expand_word (Parse.file_options file))
          in
          List.iter
            (fun (n, _) ->
              if not (List.mem n file_option_names) then
                fail ("--" ^ n ^ " is not an option of an input file"))
            opts;
          let given n =
            List.exists
              (fun a ->
                a = "--" ^ n
                || String.starts_with ~prefix:("--" ^ n ^ "=") a
                || (n = "jobs" && String.starts_with ~prefix:"-j" a))
              rest
          in
          file_options_used :=
            List.concat_map
              (fun (n, v) -> ("--" ^ n) :: Option.to_list v)
              (List.filter (fun (n, _) -> not (given n)) opts);
          Array.of_list ((prog :: "qda" :: "prove" :: !file_options_used) @ rest)
      )
  | _ -> argv

(** Where a proof was stopped, below its result. *)
let print_progress = List.iter (Printf.printf "        %s\n%!")

let print_stats () =
  if !stats then (
    Printf.printf "\n-- statistics\n";
    Printf.printf "%s\n" (Basic_assertions.statistics ());
    Printf.printf "z3: %d calls, %d cache hits, %.1f s\n" !Smt.calls
      !Smt.cache_hits !Smt.solver_time;
    (* the limits: how often each was hit, and the largest values seen *)
    let hits =
      List.map
        (fun k -> (k, Hashtbl.find Smt.hits_total k))
        (List.sort compare (List.of_seq (Hashtbl.to_seq_keys Smt.hits_total)))
    in
    Printf.printf "limits hit: %s\n"
      (if hits = [] then "none"
       else
         String.concat ", "
           (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n) hits));
    Printf.printf "largest values: %s\n%!"
      (String.concat ", "
         (List.map
            (fun (k, v) -> Printf.sprintf "%s %d" k v)
            (List.sort compare (List.of_seq (Hashtbl.to_seq Smt.maxima))))))

(* ------------------------------------------------------------------------- *)
(* The order of the attempts (doc/qda/strategy.md)                           *)
(* ------------------------------------------------------------------------- *)

(** Q(w) => \@w f with the program: as a contract of a loop or recursion
    ([Contract_prover]); then, if it is about iterations, by [Iteration_prover],
    or else as one question to [Symex_prover] ([Basic_assertions]). *)
let by_program name (f : form) =
  if !Kernel.prog.procs = [] && !Kernel.prog.externs = [] then None
  else
    (* a variant assertion is about one iteration or call *)
    Proof_helpers.(
      (if Plan.is_variant f then None else Contract_prover.prove name f)
      |? fun () ->
      if Iteration_prover.has_iterations f then Iteration_prover.prove f
      else Basic_assertions.question (Lemmas.general f))

(** f for any frame, by logic from the assertions before it or else with the
    program; then => \@eps f. *)
let prove_formula name (f : form) =
  match
    Proof_helpers.(Assertion_prover.by_logic f |? fun () -> by_program name f)
  with
  | Some d -> Assertion_prover.accept name f d
  | None -> None

(** Where the proof is now, for the report of one that is stopped: the most
    frames that symbolic execution entered again per procedure, the limits hit,
    and the goal it was at. *)
let progress () =
  let entered =
    Hashtbl.fold
      (fun g (n, loop) acc ->
        (n, (Program.find_proc !Kernel.prog g).name, loop) :: acc)
      Symex_prover.entered []
    |> List.sort (fun a b -> compare b a)
    |> List.map (fun (n, name, loop) ->
        Printf.sprintf "%s %s: entered again %d times"
          (if loop then "loop" else "recursion")
          name n)
  in
  let goal =
    match !Symex_prover.current with
    | Some s ->
        [
          "goal: "
          ^ String.concat ", "
              (List.map string_of_sf
                 (List.filter
                    (fun f -> not (isQ f))
                    (Seq.FS.elements s.Seq.succ)));
        ]
    | None -> []
  in
  let hits =
    match List.sort compare (List.of_seq (Hashtbl.to_seq Smt.hits)) with
    | [] -> []
    | l ->
        [
          "limits hit: "
          ^ String.concat ", "
              (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n) l);
        ]
  in
  (("proving: " ^ !Symex_prover.assertion) :: entered) @ hits @ goal

type outcome =
  | Proved of Deriv.t
  | Failed
  | Timed_out of string list  (** where it was stopped *)

type cost = {
  time : float;
  steps : int;
  rlimit : int;
  hit : (string * int) list;
}
(** What an assertion cost: its time, steps and solver units, and the limits it
    hit (option, times). *)

(* the closed assumptions and assertions about the predicates alone (axioms):
   given to the solver in the proofs that name them after by *)
let closed : (string, form) Hashtbl.t = Hashtbl.create 16

let note_closed name f =
  if Parse.closed_formula f then Hashtbl.replace closed name f

(** The proof of the assertion [g], with itself and the assumptions and
    assertions its by names (no others); [steps], [timeout]: its budget
    (--proof-steps, --timeout). *)
let prove_goal ?steps ?timeout (g : Parse.goal) =
  let axioms =
    List.filter (Hashtbl.mem closed) (List.sort_uniq compare g.gusing)
  in
  Smt.axiom_names := axioms;
  Smt.axioms := List.map (Hashtbl.find closed) axioms;
  Hashtbl.reset Smt.hits;
  Hashtbl.reset Symex_prover.entered;
  Symex_prover.assertion := g.gname;
  Symex_prover.current := None;
  Lemmas.only := Some (g.gname :: g.gusing);
  Kernel.proving := Some (g.gname, g.gusing);
  let t0 = Unix.gettimeofday ()
  and s0 = !Smt.steps_count
  and r0 = !Smt.rlimit_used in
  let o =
    Fun.protect
      ~finally:(fun () ->
        Lemmas.only := None;
        Kernel.proving := None)
      (fun () ->
        match
          Smt.with_budget ?secs:timeout steps (fun () ->
              prove_formula g.gname g.gform)
        with
        | Some d -> Proved d
        | None -> Failed
        | exception Smt.Timeout -> Timed_out (progress ()))
  in
  ( o,
    {
      time = Unix.gettimeofday () -. t0;
      steps = !Smt.steps_count - s0;
      rlimit = !Smt.rlimit_used - r0;
      hit = List.of_seq (Hashtbl.to_seq Smt.hits);
    } )

(* the hypotheses assumed so far by [proves_from] (each once) *)
let hypotheses : (string, unit) Hashtbl.t = Hashtbl.create 16

(** The cost of a proof in its line: the time, with --stats the steps and solver
    units; for one not proved ([failed]), the limits it hit. *)
let cost_text (c : cost) failed =
  let units n =
    if n >= 1_000_000 then Printf.sprintf "%.1fM" (float_of_int n /. 1e6)
    else if n >= 1000 then Printf.sprintf "%dk" (n / 1000)
    else string_of_int n
  in
  let base =
    took c.time
    ^
    if !stats then
      Printf.sprintf ", %d steps, rlimit %s" c.steps (units c.rlimit)
    else ""
  in
  let hits = List.sort compare (List.map fst c.hit) in
  if failed && hits <> [] then base ^ "; " ^ String.concat " " hits else base

(** --proofs: the derivation [d] of [name], after every lemma it depends on. *)
let derivation name d =
  String.concat ""
    (List.map
       (fun (l : Lemmas.lemma) ->
         match l.origin with
         | Lemmas.Basic d' ->
             Printf.sprintf
               "\n\
                -- lemma %s (basic dependent assertion, symbolic execution):\n\
                %s"
               l.name (Deriv.to_string d')
         | Lemmas.Cyclic d' ->
             Printf.sprintf "\n-- lemma %s (cyclic proof):\n%s" l.name
               (Deriv.to_string d')
         | Lemmas.Assumed -> Printf.sprintf "\n-- lemma %s (assumed)\n" l.name)
       (Lemmas.dependencies d))
  ^ Printf.sprintf "\n-- %s:\n%s\n" name (Deriv.to_string d)

type opts = {
  prove_recursive : bool;
  proofs : bool;
  stats_opt : bool;
  fatal_warnings : bool;
  quiet_opt : bool;
  silent : bool;
  proof_trace : bool;
  smt_dump : string option;
  proof_steps : int option;
  timeout : float option;
  rlimit : int option;
  unroll : int option;
  unroll_warn : int option;
  jobs : int option;
}
(** The options of cyclist qda prove. cyclist qda link takes them too, for its
    proofs and the runs of cyclist qda prove it starts, and cyclist qda run for
    its linking. *)

let no_opts =
  {
    prove_recursive = false;
    proofs = false;
    stats_opt = false;
    fatal_warnings = false;
    quiet_opt = false;
    silent = false;
    proof_trace = false;
    smt_dump = None;
    proof_steps = None;
    timeout = None;
    rlimit = None;
    unroll = None;
    unroll_warn = None;
    jobs = None;
  }

(** The options given in [o], as on a command line. *)
let args_of o =
  let flag b n = if b then [ "--" ^ n ] else [] in
  let opt v n f = match v with Some x -> [ "--" ^ n; f x ] | None -> [] in
  flag o.prove_recursive "prove-recursive"
  @ flag o.proofs "proofs" @ flag o.stats_opt "stats"
  @ flag o.fatal_warnings "fatal-warnings"
  @ flag o.quiet_opt "quiet" @ flag o.silent "silent"
  @ flag o.proof_trace "proof-trace"
  @ opt o.smt_dump "smt-dump" Fun.id
  @ opt o.proof_steps "proof-steps" string_of_int
  @ opt o.timeout "timeout" Float.to_string
  @ opt o.rlimit "rlimit" string_of_int
  @ opt o.unroll "unroll" string_of_int
  @ opt o.unroll_warn "unroll-warn" string_of_int
  @ opt o.jobs "jobs" string_of_int

(** The options [o] in effect for the proofs from now on (--silent is applied by
    the command). *)
let setup o =
  quiet := o.quiet_opt;
  stats := o.stats_opt;
  Symex_prover.max_iterations := Option.value ~default:max_int o.unroll;
  (* with a bound, the unrolling is intended: no warning unless asked *)
  (Symex_prover.warn_iterations :=
     match (o.unroll_warn, o.unroll) with
     | Some n, _ -> n
     | None, Some _ -> 0
     | None, None -> Symex_prover.warn_default);
  Warn.fatal := o.fatal_warnings;
  Symex_prover.trace := o.proof_trace;
  Smt.trace_fail := o.proof_trace;
  Proof_helpers.trace := o.proof_trace;
  Smt.dump_dir := o.smt_dump;
  Smt.rlimit := Option.value ~default:Smt.rlimit_default o.rlimit

(** The formula [f] (named [name], a name not used before) proved from the
    formulas [hyps] alone, each assumed under its name, with the program in
    [Kernel.prog], as an assertion with the options [o]: the outcome, its cost,
    the names of the hypotheses the proof uses, and with --proofs its
    derivation, under the name [shown]. *)
let proves_from o (hyps : (string * form) list) ~shown name (f : form) =
  List.iter (fun (n, h) -> note_closed n h) hyps;
  List.iter
    (fun (n, h) ->
      if not (Hashtbl.mem hypotheses n) then (
        Hashtbl.replace hypotheses n ();
        Assertion_prover.assume n h))
    hyps;
  let goal n f using =
    {
      Parse.gname = n;
      gform = f;
      gline = 0;
      gassume = using = [];
      gfile = None;
      gusing = using;
      ghelper = false;
    }
  in
  let g = goal name f (List.map fst hyps) in
  Contract_prover.edges :=
    Plan.rely_edges !Kernel.prog (g :: List.map (fun (n, h) -> goal n h []) hyps);
  match prove_goal ?steps:o.proof_steps ?timeout:o.timeout g with
  | Proved d, c ->
      let used =
        List.filter_map
          (fun (l : Lemmas.lemma) ->
            if List.mem_assoc l.name hyps then Some l.name else None)
          (Lemmas.dependencies d)
      in
      (`Proved, c, used, if o.proofs then derivation shown d else "")
  | Failed, c -> (`Failed, c, [], "")
  | Timed_out _, c -> (`Timed_out, c, [], "")

type tally = {
  basic : int * int * int * int * float;
  calls : int;
  cache_hits : int;
  solver_time : float;
  hits_total : (string * int) list;
  maxima : (string * int) list;
}
(** The counters of --stats, of a job (to be added to those of the run). *)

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
  let less l0 l =
    List.filter_map
      (fun (k, n) ->
        let d = n - Option.value ~default:0 (List.assoc_opt k l0) in
        if d > 0 then Some (k, d) else None)
      l
  in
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
  List.iter
    (fun (k, n) ->
      Hashtbl.replace Smt.hits_total k
        (n + Option.value ~default:0 (Hashtbl.find_opt Smt.hits_total k)))
    t.hits_total;
  List.iter (fun (k, v) -> Smt.note_max k v) t.maxima

(** [f] on each item of [l], with --jobs up to [jobs] at a time, each in a
    process of its own: the results in the order of [l], each after what it
    printed. A job that ends without a result (a fatal warning) ends the run
    with its exit status, and the others are stopped. *)
let parallel_map jobs (f : 'a -> 'b) (l : 'a list) : 'b list =
  if jobs <= 1 || List.length l <= 1 then List.map f l
  else
    let items = Array.of_list l in
    let n = Array.length items in
    let results = Array.make n None and finished = Array.make n None in
    let running = Hashtbl.create 16 and next = ref 0 and shown = ref 0 in
    let remove fs =
      List.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) fs
    in
    let stop_all () =
      Hashtbl.iter
        (fun pid (_, out, res) ->
          (try Unix.kill pid Sys.sigterm with Unix.Unix_error _ -> ());
          remove [ out; res ])
        running;
      Hashtbl.reset running;
      Array.iter
        (Option.iter (fun (out, res, _) -> remove [ out; res ]))
        finished
    in
    let start i =
      let out = Filename.temp_file "qda-job" ".out"
      and res = Filename.temp_file "qda-job" ".res" in
      flush_all ();
      match Unix.fork () with
      | 0 ->
          Sys.set_signal Sys.sigint Sys.Signal_default;
          Sys.set_signal Sys.sigterm Sys.Signal_default;
          let t0 = tally () in
          let fd = Unix.openfile out [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          Unix.dup2 fd Unix.stdout;
          Unix.close fd;
          let r = f items.(i) in
          let oc = open_out_bin res in
          Marshal.to_channel oc (r, since t0 (tally ())) [];
          close_out oc;
          flush_all ();
          Unix._exit 0
      | pid -> Hashtbl.replace running pid (i, out, res)
    in
    (* the results in order, as far as they are in *)
    let show () =
      while !shown < n && finished.(!shown) <> None do
        let out, res, status = Option.get finished.(!shown) in
        let ic = open_in_bin out in
        print_string (In_channel.input_all ic);
        close_in ic;
        flush stdout;
        (match
           try
             let ic = open_in_bin res in
             Fun.protect
               ~finally:(fun () -> close_in ic)
               (fun () -> Some (Marshal.from_channel ic))
           with _ -> None
         with
        | Some (r, t) ->
            add_tally t;
            results.(!shown) <- Some r
        | None ->
            stop_all ();
            exit (match status with Unix.WEXITED k when k <> 0 -> k | _ -> 2));
        remove [ out; res ];
        finished.(!shown) <- None;
        incr shown
      done
    in
    let on_signal code =
      Sys.Signal_handle
        (fun _ ->
          stop_all ();
          exit code)
    in
    let old_int = Sys.signal Sys.sigint (on_signal 130)
    and old_term = Sys.signal Sys.sigterm (on_signal 143) in
    while !shown < n do
      while !next < n && Hashtbl.length running < jobs do
        start !next;
        incr next
      done;
      (match Unix.wait () with
      | pid, status -> (
          match Hashtbl.find_opt running pid with
          | Some (i, out, res) ->
              Hashtbl.remove running pid;
              finished.(i) <- Some (out, res, status)
          | None -> ())
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> ());
      show ()
    done;
    Sys.set_signal Sys.sigint old_int;
    Sys.set_signal Sys.sigterm old_term;
    Array.to_list (Array.map Option.get results)

let run file o =
  if o.silent then silence ();
  setup o;
  let print = o.proofs
  and steps = o.proof_steps
  and timeout = o.timeout
  and jobs = Option.value ~default:1 o.jobs in
  (* stopped from outside (Ctrl-C, kill, the timeout of a test suite) or by a
     warning (--fatal-warnings): where the proof was *)
  let started = ref false in
  (* the assertions without a result, the one being proved first *)
  let untried = ref (fun () -> []) in
  (* --jobs: the jobs still running are stopped, and their files removed *)
  let stop_jobs = ref (fun () -> ()) in
  (* the note of an assertion not proved: for a helper, the main
     assertions that need it (empty for the others) *)
  let helper_of = ref (fun (_ : string) -> "") in
  let aborted n = status `Fail n "aborted" [ !helper_of n ] in
  let stop code =
    Option.iter
      (fun f -> try Sys.remove f with Sys_error _ -> ())
      !Smt.query_file;
    !stop_jobs ();
    if !started then (
      aborted !Symex_prover.assertion;
      print_progress (progress ());
      (match !untried () with
      | [] | [ _ ] -> ()
      | _ :: rest ->
          status `Fail (String.concat ", " rest) "not tried" [];
          Printf.printf
            "(--proof-steps N or --timeout SECONDS ends an assertion and goes \
             on with the next)\n");
      print_stats ());
    exit code
  in
  Sys.set_signal Sys.sigint (Sys.Signal_handle (fun _ -> stop 130));
  Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ -> stop 143));
  (Warn.abort := fun () -> stop 2);
  (try ignore (Derived.check_fixed ())
   with Kernel.Inapplicable msg ->
     Printf.eprintf "a derived rule is not justified: %s\n" msg;
     exit 2);
  (* the checksum of the file as it is read: the proof is recorded only if
     it is the same at the end *)
  let sum0 =
    try Some (Parse.file_sum file)
    with Parse.Parse_error _ | Sys_error _ -> None
  in
  let inp =
    try Parse.parse_input_file file
    with Parse.Parse_error msg ->
      error msg;
      exit 2
  in
  Kernel.prog := inp.program;
  (helper_of :=
     fun n ->
       match List.find_opt (fun (g : Parse.goal) -> g.gname = n) inp.goals with
       | Some g when g.ghelper ->
           (* the assertions that name n after by, directly or through
              others; of them the main ones (not helpers) *)
           let rec up seen = function
             | [] -> seen
             | m :: rest ->
                 let users =
                   List.filter_map
                     (fun (g : Parse.goal) ->
                       if List.mem m g.gusing && not (List.mem g.gname seen)
                       then Some g.gname
                       else None)
                     inp.goals
                 in
                 up (users @ seen) (users @ rest)
           in
           let needed = up [] [ n ] in
           let mains =
             List.filter_map
               (fun (g : Parse.goal) ->
                 if List.mem g.gname needed && (not g.ghelper) && not g.gassume
                 then Some g.gname
                 else None)
               inp.goals
           in
           if mains = [] then "helper of no main assertion"
           else "helper of " ^ String.concat ", " mains
       | _ -> "");
  (* a helper that no main assertion needs *)
  List.iter
    (fun (g : Parse.goal) ->
      if g.ghelper && !helper_of g.gname = "helper of no main assertion" then
        Warn.report
          "%s: helper of no main assertion: none names it after by, directly \
           or through other helpers"
          g.gname)
    inp.goals;
  Smt.predicates := inp.predicates;
  List.iter (fun (g : Parse.goal) -> note_closed g.gname g.gform) inp.goals;
  if !file_options_used <> [] then
    say "options: %s\n%!" (String.concat " " !file_options_used);
  (* the assumptions not discharged, as in the verdict *)
  List.iter (fun n -> status `Trust n "assumed" []) inp.trusted;
  (* the files read, relative to the input file *)
  let rel g =
    if Filename.is_relative g then Filename.concat (Filename.dirname file) g
    else g
  in
  let read = List.map (fun g -> (g, rel g)) inp.files_read in
  (* --prove-recursive: the files read whose proof is missing or outdated
     are proved first, each by a run of its own with the same options (where
     the files they read are proved first) *)
  if o.prove_recursive then (
    let ran = ref false in
    List.iter
      (fun (g, path) ->
        if Parse.not_verified path <> None then (
          ran := true;
          Printf.printf "...proving %s\n%!" (Filename.basename g);
          let args =
            Array.map (fun a -> if a = file then path else a) Sys.argv
          in
          let pid =
            Unix.create_process Sys.executable_name args Unix.stdin Unix.stdout
              Unix.stderr
          in
          ignore (Unix.waitpid [] pid)))
      read;
    if !ran then Printf.printf "...proving %s\n%!" (Filename.basename file));
  (* the files read: proved, with the checksum of their present contents;
     if they are about other programs than that of this file, this file is
     fully verified only by linking with them *)
  let linking = ref false in
  List.iter
    (fun (g, path) ->
      let others =
        try Parse.other_programs ~own:inp.program_files path
        with Parse.Parse_error _ | Sys_error _ -> []
      in
      if others <> [] then linking := true;
      proof_line (Filename.basename g) (Parse.not_verified path))
    read;
  let n_proved = ref 0 and n_failed = ref 0 and n_timed_out = ref 0 in
  let cost = cost_text in
  let reported = ref [] in
  (untried :=
     fun () ->
       let left =
         List.filter_map
           (fun (g : Parse.goal) ->
             if g.gassume || List.mem g.gname !reported then None
             else Some g.gname)
           inp.goals
       in
       let now = !Symex_prover.assertion in
       now :: List.filter (( <> ) now) left);
  (* the result of an assertion: its line, then (--proofs) its derivation
     with the lemmas it uses, or where it was stopped *)
  let note (g : Parse.goal) =
    match !helper_of g.gname with "" -> "" | h -> "; " ^ h
  in
  let line (g : Parse.goal) kind c why =
    reported := g.gname :: !reported;
    match kind with
    | `Proved ->
        incr n_proved;
        status `Ok g.gname "proved" [ cost c false ]
    | `Failed ->
        incr n_failed;
        status `Fail g.gname "not proved" [ cost c true ^ why ^ note g ]
    | `Timed_out ->
        incr n_timed_out;
        status `Fail g.gname "timeout" [ cost c false ^ note g ]
  in
  let details (g : Parse.goal) = function
    | Proved d when print -> Printf.printf "%s%!" (derivation g.gname d)
    | Timed_out where -> print_progress where
    | _ -> ()
  in
  let kind_of = function
    | Proved _ -> `Proved
    | Failed -> `Failed
    | Timed_out _ -> `Timed_out
  in
  Contract_prover.edges := Plan.rely_edges !Kernel.prog inp.goals;
  (* an assertion counts as proved if its proof is found and the assertions
     of this file that it names count as proved *)
  let local = Hashtbl.create 16 and proved = Hashtbl.create 16 in
  List.iter
    (fun (g : Parse.goal) ->
      if not g.gassume then Hashtbl.replace local g.gname ())
    inp.goals;
  let counted (g : Parse.goal) kind c =
    match
      ( kind,
        List.filter
          (fun n -> Hashtbl.mem local n && not (Hashtbl.mem proved n))
          g.gusing )
    with
    | `Proved, [] ->
        Hashtbl.replace proved g.gname ();
        line g `Proved c ""
    | `Proved, ns ->
        line g `Failed c ("; uses " ^ String.concat ", " ns ^ ", not proved")
    | k, _ -> line g k c ""
  in
  (if jobs <= 1 then (
     started := true;
     (* the assertions in the order of the file: each with what it names; one
       not proved is used by its statement by those that name it *)
     List.iter
       (fun (g : Parse.goal) ->
         if g.gassume then Assertion_prover.assume g.gname g.gform
         else
           let o, c = prove_goal ?steps ?timeout g in
           (match o with
           | Proved _ -> ()
           | _ ->
               if Lemmas.find g.gname = None then
                 Assertion_prover.assume g.gname g.gform);
           counted g (kind_of o) c;
           details g o)
       inp.goals;
     started := false)
   else
     (* --jobs: each assertion is proved in a process of its own, with what it
       names assumed there (a proof uses what it names by its statement, and
       only earlier ones: no job waits for another). A result is reported as
       soon as its job and those of the assertions it names are done; an
       assertion counts as proved if its proof is found and what it names
       counts as proved. *)
     let goals = Array.of_list inp.goals in
     let asserts =
       List.filter
         (fun i -> not goals.(i).Parse.gassume)
         (List.init (Array.length goals) Fun.id)
     in
     let running = Hashtbl.create 16 and finished = Hashtbl.create 16 in
     let job i =
       let g = goals.(i) in
       let out = Filename.temp_file "qda-job" ".out"
       and res = Filename.temp_file "qda-job" ".res" in
       flush_all ();
       match Unix.fork () with
       | 0 ->
           Sys.set_signal Sys.sigint Sys.Signal_default;
           Sys.set_signal Sys.sigterm Sys.Signal_default;
           (stop_jobs := fun () -> ());
           let t0 = tally () in
           let fd = Unix.openfile out [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
           Unix.dup2 fd Unix.stdout;
           Unix.close fd;
           for k = 0 to i - 1 do
             if List.mem goals.(k).gname g.gusing then
               Assertion_prover.assume goals.(k).gname goals.(k).gform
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
     let remove fs =
       List.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) fs
     in
     let rest = ref asserts and done_ = Hashtbl.create 16 in
     (* the result of the finished job [i]: its line and its output; its exit
       status *)
     let report_one i =
       let g = goals.(i) and out, res, status = Hashtbl.find finished i in
       (match
          try
            let ic = open_in_bin res in
            Fun.protect
              ~finally:(fun () -> close_in ic)
              (fun () -> Some (Marshal.from_channel ic))
          with _ -> None
        with
       | Some
           ((kind : [ `Proved | `Failed | `Timed_out ]), (c : cost), (t : tally))
         ->
           add_tally t;
           counted g kind c
       | None -> (
           (* the job was stopped: by a fatal warning, its output says where;
             by a signal, nothing *)
           match status with
           | Unix.WEXITED n when n <> 0 -> reported := g.gname :: !reported
           | _ ->
               line g `Failed
                 { time = 0.; steps = 0; rlimit = 0; hit = [] }
                 "; stopped"));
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
              else if
                Hashtbl.fold (fun _ (k, _, _) b -> b || k = i) running false
              then aborted goals.(i).Parse.gname)
            asserts;
          if !rest <> [] then
            status `Fail
              (String.concat ", "
                 (List.map (fun i -> goals.(i).Parse.gname) !rest))
              "not tried" [];
          flush stdout;
          Hashtbl.iter
            (fun pid (_, out, res) ->
              (try Unix.kill pid Sys.sigterm with Unix.Unix_error _ -> ());
              remove [ out; res ])
            running;
          Hashtbl.reset running);
     (* the results that are in and decided: a finished job whose named
       assertions are reported (whether it counts as proved depends on them),
       as soon as that is so *)
     let report_ready () =
       let ready i =
         List.for_all
           (fun n -> (not (Hashtbl.mem local n)) || Hashtbl.mem done_ n)
           goals.(i).Parse.gusing
       in
       let continue = ref true in
       while !continue do
         match
           List.find_opt (fun i -> Hashtbl.mem finished i && ready i) asserts
         with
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
     the checksum of its present contents); the axioms and assumptions not
     proved make it conditional: those of the file and of the files read,
     without the proof obligations proved here; and so do files read about
     other programs (fully verified after linking with them, cyclist qda
     link) *)
  let not_verified =
    List.filter_map
      (fun (g, path) ->
        Option.map
          (fun (why, _) -> Filename.basename g ^ ": " ^ why)
          (Parse.not_verified path))
      read
  in
  (* the counts that are not 0 *)
  let counts =
    String.concat ", "
      (List.filter_map
         (fun (n, w) ->
           if n > 0 then Some (Printf.sprintf "%d %s" n w) else None)
         [
           (!n_proved, "proved");
           (!n_failed, "not proved");
           (!n_timed_out, "timeout");
         ])
  in
  let failed = not_verified <> [] || !n_failed > 0 || !n_timed_out > 0 in
  (if failed then verdict "FAILURE" (counts :: not_verified)
   else
     let open_ = inp.trusted in
     let extra =
       (if open_ = [] then [] else [ "assuming: " ^ some_names open_ ])
       @ if !linking then [ "link to verify" ] else []
     in
     verdict
       (if open_ = [] && not !linking then "VERIFIED"
        else "CONDITIONALLY VERIFIED")
       (counts :: extra);
     (* the record that the file is proved *)
     let sum1 =
       try Some (Parse.file_sum file)
       with Parse.Parse_error _ | Sys_error _ -> None
     in
     if sum1 = None || sum1 <> sum0 then
       Warn.report
         "the file, its program or a file that it reads changed during the \
          proof: the proof is not recorded"
     else
       try
         let oc = open_out (Parse.verified_file file) in
         Fun.protect
           ~finally:(fun () -> close_out oc)
           (fun () -> output_string oc (Parse.record_text (Option.get sum1)))
       with Sys_error msg -> Warn.report "the proof is not recorded: %s" msg);
  print_stats ();
  if failed then exit 1

(** The exit statuses of the commands of cyclist qda for their help: [ok] (0)
    and [failure] (1) as described, 2 for an error, 130 and 143 for a run
    stopped (cmdliner's 123 to 125 do not occur: cyclist maps them to 2). *)
let exits ~ok ~failure =
  let on_ok = ok and on_failure = failure in
  Cmd.Exit.
    [
      info 0 ~doc:on_ok;
      info 1 ~doc:on_failure;
      info 2
        ~doc:
          "on an error: a file not accepted, an error of the command line, a \
           warning with $(b,--fatal-warnings), or an internal error.";
      info 130 ~doc:"when stopped by Ctrl-C (SIGINT).";
      info 143 ~doc:"when stopped by SIGTERM.";
    ]

(** The options of cyclist qda prove as a term; [hidden]: not in the help (of a
    command that passes them on, whose help refers to this one). *)
let opts_term ~hidden =
  let sec s = if hidden then Manpage.s_none else s in
  let output = sec "OUTPUT OPTIONS"
  and debug = sec "DEBUGGING OPTIONS"
  and limits = sec "LIMITS"
  and other = sec Manpage.s_options in
  let flag name docs doc = Arg.(value & flag & info [ name ] ~docs ~doc) in
  let some c name docv docs doc =
    Arg.(value & opt (some c) None & info [ name ] ~docv ~docs ~doc)
  in
  let prove_recursive =
    flag "prove-recursive" other
      "Prove the files read by $(b,use_proved) whose proof is missing or \
       outdated first, each by a run of its own with the same options, the \
       files they read first. Without it, a file read must be proved already: \
       its record $(i,FILE).verified, written by a run that verifies it, must \
       have the trust version of this prover and the checksum of its present \
       contents (with its program and the files it reads); otherwise the \
       verdict is $(b,FAILURE)."
  in
  let proof_trace =
    flag "proof-trace" debug "Print the search on stderr, also where it fails."
  in
  let stats_opt =
    flag "stats" output
      "Print the steps and solver units of each proof, and statistics after \
       the results: basic dependent assertions, solver calls, the limits hit \
       and the largest values reached."
  in
  let fatal_warnings =
    flag "fatal-warnings" output
      "Stop at the first warning. The test suite uses it."
  in
  let smt_dump =
    some Arg.string "smt-dump" "DIR" debug
      "Write every query of the arithmetic oracle to the directory $(docv)."
  in
  let quiet_opt =
    flag "quiet" output
      "Print only the problems (the $(b,FAIL) lines, a warning or an error) \
       and the verdict."
  in
  let silent =
    flag "silent" output
      "Print nothing: the exit status gives the verdict (0 VERIFIED or \
       CONDITIONALLY VERIFIED, 1 FAILURE, 2 an error)."
  in
  let proofs =
    flag "proofs" output
      "Print the derivation of each proof and every lemma it depends on."
  in
  let proof_steps =
    some Arg.int "proof-steps" "N" limits
      "The budget of each proof in steps of the proof search (a search step, a \
       rule application of the tableau, a step of symbolic execution or of the \
       matching of a member, a solver query): one not found within it is a \
       $(b,timeout), a search that ends without a proof is $(b,not proved). \
       Without it, there is no limit."
  in
  let timeout =
    some Arg.float "timeout" "SECONDS" limits
      "The time of each proof, as with $(b,--proof-steps): $(b,timeout) if not \
       found within it. Unlike the steps, it depends on the speed of the \
       machine."
  in
  let rlimit =
    some Arg.int "rlimit" "N" limits
      (Printf.sprintf
         "The resource limit of each solver query (Z3's rlimit; default: %d). \
          Z3 may not end on a query without it; a query that reaches it counts \
          as not proved."
         Smt.rlimit_default)
  in
  let unroll =
    some Arg.int "unroll" "N" limits
      "The frames that symbolic execution enters again at most (loop \
       iterations and recursive calls), per procedure: a proof that needs more \
       is $(b,not proved). Without it, there is no limit, and the proof of an \
       assertion about a loop without a fitting invariant may not end."
  in
  let unroll_warn =
    some Arg.int "unroll-warn" "N" limits
      (Printf.sprintf
         "Print a warning on stderr when symbolic execution enters a procedure \
          again for the $(docv)th time, once per proof and procedure (0: \
          never; default: %d, and 0 with $(b,--unroll)). It does not limit the \
          search."
         Symex_prover.warn_default)
  in
  let jobs =
    Arg.(
      value
      & opt (some int) None
      & info [ "jobs"; "j" ] ~docv:"N" ~docs:other
          ~doc:
            "Make up to $(docv) proofs at a time, each in a process of its own \
             (default: 1). An assertion uses only what it names after $(b,by), \
             by its statement, so no proof waits for another; one counts as \
             proved if what it names does. An input file may give it, also by \
             an environment variable.")
  in
  Term.(
    const
      (fun
        prove_recursive
        proofs
        stats_opt
        fatal_warnings
        quiet_opt
        silent
        proof_trace
        smt_dump
        proof_steps
        timeout
        rlimit
        unroll
        unroll_warn
        jobs
      ->
        {
          prove_recursive;
          proofs;
          stats_opt;
          fatal_warnings;
          quiet_opt;
          silent;
          proof_trace;
          smt_dump;
          proof_steps;
          timeout;
          rlimit;
          unroll;
          unroll_warn;
          jobs;
        })
    $ prove_recursive $ proofs $ stats_opt $ fatal_warnings $ quiet_opt $ silent
    $ proof_trace $ smt_dump $ proof_steps $ timeout $ rlimit $ unroll
    $ unroll_warn $ jobs)

let cmd =
  let file =
    Arg.(
      required
      & pos 0 (some file) None
      & info [] ~docv:"FILE"
          ~doc:"A QDA input file (.qda.md), with the program it names.")
  in
  let man =
    [
      `S Manpage.s_arguments;
      `S Manpage.s_options;
      `S "OUTPUT OPTIONS";
      `P "What is printed besides the results.";
      `S "DEBUGGING OPTIONS";
      `P "The inside of the search, for debugging the prover.";
      `S "LIMITS";
      `P
        "By default only the solver queries are limited: the search for a \
         proof goes on until it finds one, has tried everything, or is stopped \
         (Ctrl-C). A proof that is stopped reports where it was.";
    ]
  in
  Cmd.v
    (Cmd.info "prove"
       ~exits:
         (exits ~ok:"with the verdict VERIFIED or CONDITIONALLY VERIFIED."
            ~failure:"with the verdict FAILURE.")
       ~doc:
         "Prove the assertions of a QDA input file and print for each whether \
          it is proved."
       ~man:
         ([
            `S Manpage.s_description;
            `P
              "Proves the assertions of $(i,FILE), a QDA input file (.qda.md) \
               with the program it names, by the cyclic proof search with \
               symbolic execution (doc/qda/strategy.md). Each line starts with \
               $(b,ok), $(b,FAIL) or $(b,trust). It lists the axioms and \
               assumptions of the file ($(b,trust)), then every assertion: \
               $(b,proved), $(b,not proved) (the search ended without a proof; \
               with the limits it hit) or $(b,timeout) (not proved within the \
               budget). The options of the group LIMITS and $(b,--jobs) can \
               also be given in $(i,FILE) (as $(b,options --proof-steps 220000 \
               --rlimit 1000000;)), and an option given on the command line \
               wins.";
            `P
              "$(b,cyclist qda link) and $(b,cyclist qda run) take these \
               options too, for their proofs.";
          ]
         @ man))
    Term.(const run $ file $ opts_term ~hidden:false)

let rules () =
  List.iter
    (fun sc -> print_endline (Kernel.string_of_schema sc))
    (Derived.check_fixed ())

let rules_cmd =
  Cmd.v
    (Cmd.info "rules"
       ~exits:
         Cmd.Exit.
           [
             info 0 ~doc:"on success.";
             info 2
               ~doc:
                 "on an error (a derived rule not justified, an error of the \
                  command line).";
           ]
       ~doc:
         "Print the schemas of the derived rules and their derivations from \
          primitive rules.")
    Term.(const rules $ const ())
