(* The single entry point for every prover in the distribution. Each command
   module lives next to the library it drives; this module only assembles them
   into a command tree. *)

open Cmdliner

let group name ~doc cmds = Cmd.group (Cmd.info name ~doc) cmds

let cmds =
  [
    group "fo" ~doc:"First-order logic with inductive definitions."
      [ Fol.Prove.cmd ];
    group "ltl" ~doc:"Linear temporal logic." [ Ltl.Prove.cmd ];
    group "sl" ~doc:"Separation logic."
      [
        Seplog.Prove.cmd;
        Seplog.Disprove.cmd;
        Seplog.Modelcheck.cmd;
        Seplog.Satcheck.cmd;
        Seplog.Satexpgen.cmd;
      ];
    group "while" ~doc:"A while language over separation logic."
      [ While.Prove.cmd; While.Abduce.cmd ];
    group "asl-while" ~doc:"A while language over array separation logic."
      [ Asl_while.Prove.cmd ];
    group "proc" ~doc:"A while language with procedures."
      [ Procedure.Prove.cmd ];
    group "qda" ~doc:"Quantified dependent assertion logic for Repeat_arr."
      [ Qda.Prove.cmd; Qda.Run.cmd; Qda.Link.cmd; Qda.Prove.rules_cmd ];
    Generic.Checkproof.cmd;
  ]

let main =
  let doc = "A framework for building cyclic theorem provers" in
  let man =
    [
      `S Manpage.s_description;
      `P
        "$(tname) bundles the Cyclist provers. Each logic or language has its \
         own group of subcommands; see $(tname) $(i,COMMAND) --help for the \
         options of a particular prover.";
      `S Manpage.s_bugs;
      `P "Report issues at https://github.com/cyclist-org/cyclist/issues";
    ]
  in
  let version =
    (* Reports the package version once the project sets one (in dune-project,
       or via `dune subst` on a release); a plain dev checkout has none. *)
    match Build_info.V1.version () with
    | Some v -> Build_info.V1.Version.to_string v
    | None -> "n/a"
  in
  Cmd.group (Cmd.info "cyclist" ~version ~doc ~man) cmds

(* Proof pretty-printing is laid out to the width of the terminal, when there
   is one. Guarding on TERM keeps `tput` from writing an error to stderr when
   the output is a pipe or a log, which is how the benchmarks run. *)
let set_margin_from_terminal () =
  match Sys.getenv_opt "TERM" with
  | None | Some "" | Some "dumb" -> ()
  | Some _ -> (
      let ic = Unix.open_process_in "tput cols 2>/dev/null" in
      let line = In_channel.input_line ic in
      ignore (Unix.close_process_in ic);
      match Option.bind line (fun l -> int_of_string_opt (String.trim l)) with
      | Some cols when cols > 1 -> Format.set_margin cols
      | _ -> ())

let () =
  set_margin_from_terminal ();
  let argv = Qda.Prove.with_file_options Sys.argv in
  (* cyclist qda: the exit statuses of Unix, 2 for an error of the command
     line or an internal one (cmdliner: 124 and 125) *)
  if Array.length argv > 1 && argv.(1) = "qda" then
    (* --silent: also no message about an error of the command line *)
    let err =
      if Array.mem "--silent" argv then
        Some (Format.make_formatter (fun _ _ _ -> ()) ignore)
      else None
    in
    exit (match Cmd.eval_value ?err ~argv main with Ok _ -> 0 | Error _ -> 2)
  else exit (Cmd.eval ~argv main)
