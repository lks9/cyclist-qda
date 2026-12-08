(* The command "cyclist qda prove". *)

open Cmdliner
open Ast

(* QDA_STATS=1: where the time went *)
let print_stats () =
  if Sys.getenv_opt "QDA_STATS" = Some "1" then (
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
      (List.rev !st_searches))

let run file trace print steps timeout solver_rlimit =
  if Sys.getenv_opt "QDA_STATS" = Some "1" then
    Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ -> print_stats (); flush stdout; exit 124));
  Symex.trace := trace;
  Smt.trace_fail := trace;
  Smt.dump_dir := Sys.getenv_opt "QDA_SMT_DUMP";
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
  List.iter (fun (n, _) -> if not (List.mem n inp.axioms_read) then Printf.printf "%s: AXIOM\n%!" n) inp.axioms;
  List.iter (fun (g : Parse.goal) -> if g.gassume && g.gfile = None then Printf.printf "%s: ASSUMED\n%!" g.gname) inp.goals;
  List.iter (fun f -> Printf.printf "%s: ASSUMED\n%!" f) inp.files_read;
  (* assumptions are not proved: no loop records from them *)
  let recs = Plan.records inp.program (List.filter (fun (g : Parse.goal) -> not g.gassume) inp.goals) in
  List.iter
    (fun (r : Plan.record) ->
      Printf.printf "record %s: loop of %s, invariant %s, exit %s, variants %s\n%!" r.rname r.g.name (string_of_form r.chi)
        (match r.ret with Some f -> string_of_form f | None -> "-")
        (String.concat ", " (List.map string_of_term r.variants)))
    recs;
  Logic.steps := steps;
  Logic.timeout := timeout;
  Smt.rlimit := solver_rlimit;
  Logic.run recs inp.goals ~report:(fun g d ->
      match d with
      | Logic.Proved d ->
          Printf.printf "%s: PROVED\n%!" g.gname;
          if print then (
            List.iter
              (fun (l : Logic.lemma) ->
                match l.origin with
                | Logic.Basic d' -> Printf.printf "\n-- lemma %s (basic dependent assertion, symbolic execution):\n%s" l.name (Deriv.to_string d')
                | Logic.Cyclic d' -> Printf.printf "\n-- lemma %s (cyclic proof):\n%s" l.name (Deriv.to_string d')
                | Logic.Assumed -> Printf.printf "\n-- lemma %s (assumed)\n" l.name)
              (Logic.dependencies d);
            Printf.printf "\n-- %s:\n%s\n" g.gname (Deriv.to_string d))
      | Logic.Failed -> Printf.printf "%s: FAILED\n%!" g.gname
      | Logic.Timed_out -> Printf.printf "%s: TIMEOUT\n%!" g.gname);
  print_stats ()

let cmd =
  let file = Arg.(required & pos 0 (some file) None & info [] ~docv:"FILE") in
  let trace = Arg.(value & flag & info [ "trace" ] ~doc:"Print the search on stderr, also where it fails.") in
  let print =
    Arg.(
      value & flag
      & info [ "proofs" ]
          ~doc:"Print the derivation of each proved assertion and every lemma it depends on.")
  in
  let steps =
    Arg.(
      value
      & opt (some int) None
      & info [ "steps" ] ~docv:"N"
          ~doc:
            "The budget of each assertion (and of each contract and invariant lemma of a loop or recursion) in steps of \
             the proof search (a search step, a basic dependent assertion, a round of the cyclic search, a step of \
             symbolic execution, a solver query): an assertion not proved within it is $(b,TIMEOUT), one whose search \
             ends without a proof $(b,FAILED). Without it, there is no limit.")
  in
  let timeout =
    Arg.(
      value
      & opt (some float) None
      & info [ "timeout" ] ~docv:"SECONDS"
          ~doc:
            "The time of each assertion (and of each contract and invariant lemma), as with $(b,--steps): $(b,TIMEOUT) \
             if not proved within it. Unlike the steps, it depends on the speed of the machine.")
  in
  let solver_rlimit =
    Arg.(
      value
      & opt int 5_000_000
      & info [ "rlimit" ] ~docv:"N"
          ~doc:"The resource limit of each solver query (Z3's rlimit).")
  in
  Cmd.v (Cmd.info "prove" ~doc:"Prove the assertions of a QDA input file.") Term.(const run $ file $ trace $ print $ steps $ timeout $ solver_rlimit)

let rules () =
  List.iter (fun sc -> print_endline (Kernel.string_of_schema sc)) (Derived.check_fixed ())

let rules_cmd =
  Cmd.v
    (Cmd.info "rules" ~doc:"Print the schemas of the derived rules and their derivations from primitive rules.")
    Term.(const rules $ const ())
