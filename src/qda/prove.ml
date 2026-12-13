(* The command "cyclist qda prove". *)

open Cmdliner
open Ast

(* --stats: where the time went *)
let stats = ref false

(** The options an input file may give (options ...;): those of the group
    LIMITS, each with a value. *)
let file_option_names = [ "steps"; "timeout"; "rlimit"; "unroll"; "unroll-warn" ]

(* the options of the input file in effect: not given on the command line *)
let file_options_used : string list ref = ref []

(** The command line of cyclist qda prove with the options of its input
    file put before those given: an option given on the command line wins. *)
let with_file_options (argv : string array) =
  match Array.to_list argv with
  | prog :: "qda" :: "prove" :: rest -> (
      match List.find_opt (fun a -> Filename.check_suffix a ".qda" && Sys.file_exists a) rest with
      | None -> argv
      | Some file ->
          let fail msg = Printf.eprintf "cyclist: %s: options: %s\n" file msg; exit 124 in
          let rec pairs = function
            | [] -> []
            | w :: ws when String.starts_with ~prefix:"--" w -> (
                let w = String.sub w 2 (String.length w - 2) in
                match String.index_opt w '=' with
                | Some k -> (String.sub w 0 k, String.sub w (k + 1) (String.length w - k - 1)) :: pairs ws
                | None -> ( match ws with v :: ws -> (w, v) :: pairs ws | [] -> fail ("--" ^ w ^ " without a value")))
            | w :: _ -> fail ("expected an option, found " ^ w)
          in
          let opts = pairs (Parse.file_options file) in
          List.iter (fun (n, _) -> if not (List.mem n file_option_names) then fail ("--" ^ n ^ " is not a limit of the search")) opts;
          let given n = List.exists (fun a -> a = "--" ^ n || String.starts_with ~prefix:("--" ^ n ^ "=") a) rest in
          file_options_used := List.concat_map (fun (n, v) -> [ "--" ^ n; v ]) (List.filter (fun (n, _) -> not (given n)) opts);
          Array.of_list ((prog :: "qda" :: "prove" :: !file_options_used) @ rest))
  | _ -> argv

(** Where a proof was stopped, below its result. *)
let print_progress = List.iter (Printf.printf "  %s\n%!")

let print_stats () =
  if !stats then (
    let open Logic in
    Printf.printf "\n-- statistics\n";
    Printf.printf "basic dependent assertions: %d cache hits, %d misses (%d of them alpha-repeats), %d not proved; symex %.1f s\n"
      !st_basic_hits !st_basic_misses !st_basic_alpha !st_basic_failed !st_symex_time;
    Printf.printf "z3: %d calls, %d cache hits, %.1f s\n" !Smt.calls !Smt.cache_hits !Smt.solver_time;
    let running =
      match !st_search_start with
      | Some (t0, n0) ->
          let done_ = List.fold_left (fun a (_, n, _) -> a + n) 0 !st_rounds in
          let cur = List.length !st_rounds + 1 in
          [ (!st_search_what ^ " (stopped)", Unix.gettimeofday () -. t0, List.rev ((cur, !cctr - n0 - done_, nan) :: !st_rounds), false) ]
      | None -> []
    in
    st_searches := running @ !st_searches;
    Printf.printf "cyclist searches: %d\n" (List.length !st_searches);
    List.iter
      (fun (w, t, rs, ok) ->
        let n = List.fold_left (fun a (_, k, _) -> a + k) 0 rs in
        Printf.printf "  %-55s %7.1f s %8d nodes  %s\n" w t n (if ok then "proof at depth " ^ string_of_int (List.length rs) else "none");
        if t > 1.0 then
          Printf.printf "    rounds (depth: nodes, s): %s\n"
            (String.concat "  " (List.filter_map (fun (d, k, ts) -> if k > 0 then Some (Printf.sprintf "%d: %d, %.1f" d k ts) else None) rs)))
      (List.rev !st_searches);
    (* the limits: how often each was hit, and the largest values seen *)
    let hits = List.map (fun k -> (k, Hashtbl.find Smt.hits_total k)) (List.sort compare (List.of_seq (Hashtbl.to_seq_keys Smt.hits_total))) in
    Printf.printf "limits hit: %s\n" (if hits = [] then "none" else String.concat ", " (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n) hits));
    Printf.printf "largest values: %s\n%!"
      (String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "%s %d" k v) (List.sort compare (List.of_seq (Hashtbl.to_seq Smt.maxima))))))

let run file recursive trace print trace_cyclic print_stats_opt smt_dump show_records steps timeout solver_rlimit unroll unroll_warn =
  Symex.max_iterations := Option.value ~default:max_int unroll;
  Symex.warn_iterations := unroll_warn;
  stats := print_stats_opt;
  Logic.c_debug := trace_cyclic;
  (* stopped from outside (Ctrl-C, kill, the timeout of a test suite): where
     the proof was *)
  let started = ref false in
  (* the assertions without a result, the one being proved first *)
  let untried = ref (fun () -> []) in
  let stopped code =
    Sys.Signal_handle
      (fun _ ->
        Option.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) !Smt.query_file;
        if !started then (
          Printf.printf "%s: ABORTED\n" !Symex.assertion;
          print_progress (Logic.progress ());
          (match !untried () with
          | [] | [ _ ] -> ()
          | _ :: rest ->
              Printf.printf "not tried: %s\n(--steps N or --timeout SECONDS ends an assertion and goes on with the next)\n" (String.concat ", " rest));
          print_stats ());
        exit code)
  in
  Sys.set_signal Sys.sigint (stopped 130);
  Sys.set_signal Sys.sigterm (stopped 143);
  Symex.trace := trace;
  Smt.trace_fail := trace;
  Smt.dump_dir := smt_dump;
  Logic.trace := trace;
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
      if Parse.is_verified path then Printf.printf "%s: VERIFIED (checksum)\n%!" g else Printf.printf "%s: UNVERIFIED\n%!" g)
    read;
  (* assumptions are not proved: no loop records from them *)
  let recs = Plan.records inp.program (List.filter (fun (g : Parse.goal) -> not g.gassume) inp.goals) in
  if show_records then
  List.iter
    (fun (r : Plan.record) ->
      Printf.printf "record %s: loop of %s, invariant %s, exit %s, variants %s\n%!" r.rname r.g.name (string_of_form r.chi)
        (match r.ret with Some f -> string_of_form f | None -> "-")
        (String.concat ", " (List.map string_of_term r.variants)))
    recs;
  Logic.steps := steps;
  Logic.timeout := timeout;
  Smt.rlimit := solver_rlimit;
  let n_proved = ref 0 and n_failed = ref 0 and n_timed_out = ref 0 in
  (* the time of an assertion: milliseconds, or seconds from 10 s on *)
  let took t = if t < 10. then Printf.sprintf "%.0f ms" (t *. 1000.) else Printf.sprintf "%.1f s" t in
  (* the cost: the time, with --stats the steps and solver units; for an
     assertion not proved, the limits it hit *)
  let units n = if n >= 1_000_000 then Printf.sprintf "%.1fM" (float_of_int n /. 1e6) else if n >= 1000 then Printf.sprintf "%dk" (n / 1000) else string_of_int n in
  let cost (c : Logic.cost) failed =
    let base = took c.time ^ if !stats then Printf.sprintf ", %d steps, rlimit %s" c.steps (units c.rlimit) else "" in
    let hits = List.sort compare (List.map fst c.hit) in
    if failed && hits <> [] then base ^ "; " ^ String.concat " " hits else base
  in
  let reported = ref [] in
  (untried :=
     fun () ->
       let left = List.filter_map (fun (g : Parse.goal) -> if g.gassume || List.mem g.gname !reported then None else Some g.gname) inp.goals in
       let now = !Symex.assertion in
       now :: List.filter (( <> ) now) left);
  started := true;
  Logic.run recs inp.goals ~report:(fun g d (c : Logic.cost) ->
      reported := g.gname :: !reported;
      (match d with Logic.Proved _ -> incr n_proved | Logic.Failed -> incr n_failed | Logic.Timed_out _ -> incr n_timed_out);
      match d with
      | Logic.Proved d ->
          Printf.printf "%s: PROVED (%s)\n%!" g.gname (cost c false);
          if print then (
            List.iter
              (fun (l : Logic.lemma) ->
                match l.origin with
                | Logic.Basic d' -> Printf.printf "\n-- lemma %s (basic dependent assertion, symbolic execution):\n%s" l.name (Deriv.to_string d')
                | Logic.Cyclic d' -> Printf.printf "\n-- lemma %s (cyclic proof):\n%s" l.name (Deriv.to_string d')
                | Logic.Assumed -> Printf.printf "\n-- lemma %s (assumed)\n" l.name)
              (Logic.dependencies d);
            Printf.printf "\n-- %s:\n%s\n" g.gname (Deriv.to_string d))
      | Logic.Failed -> Printf.printf "%s: FAILED (%s)\n%!" g.gname (cost c true)
      | Logic.Timed_out where ->
          Printf.printf "%s: TIMEOUT (%s)\n%!" g.gname (cost c false);
          print_progress where);
  started := false;
  (* the verdict: every assertion proved, and every file read proved (with
     the checksum of its present contents); the assumptions that are not
     proved: those of the file and of the files read, without the proof
     obligations proved here *)
  let unverified = List.filter_map (fun (g, path) -> if Parse.is_verified path then None else Some g) read in
  (* the counts that are not 0, and what follows them *)
  let counts = List.filter_map (fun (n, w) -> if n > 0 then Some (Printf.sprintf "%d %s" n w) else None)
      [ (!n_proved, "proved"); (!n_failed, "failed"); (!n_timed_out, "timeout") ] in
  let verdict word extra =
    match String.concat ", " counts :: extra |> List.filter (( <> ) "") with
    | [] -> Printf.printf "%s\n%!" word
    | parts -> Printf.printf "%s (%s)\n%!" word (String.concat " | " parts)
  in
  Printf.printf "%s\n" (String.make 20 '-');
  (if unverified <> [] then verdict "FAILURE" [ String.concat ", " unverified ^ " unverified" ]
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
     with Sys_error msg -> Printf.eprintf "cyclist: %s\n%!" msg)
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
  let file = Arg.(required & pos 0 (some file) None & info [] ~docv:"FILE" ~doc:"A QDA input file (.qda), with the program it names.") in
  let trace = Arg.(value & flag & info [ "trace" ] ~docs:debug ~doc:"Print the search on stderr, also where it fails.") in
  let trace_cyclic =
    Arg.(value & flag & info [ "trace-cyclic" ] ~docs:debug ~doc:"Print every rule application of Cyclist's proof searches on stderr.")
  in
  let print_stats_opt =
    Arg.(
      value & flag
      & info [ "stats" ] ~docs:output
          ~doc:
            "Print the steps and solver units of each assertion, and statistics after the results: basic dependent \
             assertions, solver calls, every search with its rounds, the limits hit and the largest values reached.")
  in
  let show_records =
    Arg.(
      value & flag
      & info [ "records" ] ~docs:debug
          ~doc:"Print the loop records that the planner reads from the assertions: the loop, its invariant, exit assertion and variants.")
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
            "The budget of each assertion (and of each contract and invariant lemma of a loop or recursion) in steps of \
             the proof search (a search step, a rule application of the cyclic search, a step of symbolic execution \
             or of the matching of a member, a solver query): an assertion not proved within it is $(b,TIMEOUT), one whose search \
             ends without a proof $(b,FAILED). Without it, there is no limit.")
  in
  let timeout =
    Arg.(
      value
      & opt (some float) None
      & info [ "timeout" ] ~docv:"SECONDS" ~docs:limits
          ~doc:
            "The time of each assertion (and of each contract and invariant lemma), as with $(b,--steps): $(b,TIMEOUT) \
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
      & opt int Symex.warn_default
      & info [ "unroll-warn" ] ~docv:"N" ~docs:limits
          ~doc:
            "Print a warning on stderr when symbolic execution enters a procedure again for the $(docv)th time, once \
             per assertion and procedure (0: never). It does not limit the search.")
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
            `P "Proves the assertions of $(i,FILE), a QDA input file (.qda) with the program it names, by the cyclic \
                proof search with symbolic execution (src/qda/doc/strategy.md). It lists the axioms and assumptions \
                of the file ($(b,AXIOM), $(b,ASSUMED)), then every assertion: $(b,PROVED), $(b,FAILED) (the search \
                ended without a proof; with the limits it hit) or $(b,TIMEOUT) (not proved \
                within the budget). The options of the group LIMITS can also be given \
                in $(i,FILE) (as $(b,options --steps 220000 --rlimit 1000000;)), and an option given on the \
                command line wins.";
          ]
         @ man))
    Term.(
      const run $ file $ recursive $ trace $ print $ trace_cyclic $ print_stats_opt $ smt_dump $ show_records $ steps $ timeout $ solver_rlimit $ unroll $ unroll_warn)

let rules () =
  List.iter (fun sc -> print_endline (Kernel.string_of_schema sc)) (Derived.check_fixed ())

let rules_cmd =
  Cmd.v
    (Cmd.info "rules" ~doc:"Print the schemas of the derived rules and their derivations from primitive rules.")
    Term.(const rules $ const ())
