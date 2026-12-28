(* The command "cyclist qda run": runs a Repeat_arr program on a concrete
   input with the semantics of Exec (Table 1 of Graetz 2027). *)

open Cmdliner
open Ast

(* an input: x=5 (x[0]), a[3]=7, or a=[3,1,2] (a[0], a[1], a[2]) *)
let parse_input (s : string) : (string * (int * int) list, string) result =
  let int_of s = int_of_string_opt (String.trim s) in
  match String.index_opt s '=' with
  | None -> Error (s ^ ": expected x=v, x[i]=v or x=[v0,v1,...]")
  | Some i -> (
      let lhs = String.trim (String.sub s 0 i)
      and rhs = String.trim (String.sub s (i + 1) (String.length s - i - 1)) in
      let n = String.length rhs in
      let target =
        match String.index_opt lhs '[' with
        | Some j when lhs.[String.length lhs - 1] = ']' ->
            Option.map
              (fun k -> (String.sub lhs 0 j, Some k))
              (int_of (String.sub lhs (j + 1) (String.length lhs - j - 2)))
        | Some _ -> None
        | None -> Some (lhs, None)
      in
      match target with
      | None -> Error (s ^ ": malformed index")
      | Some (x, idx) -> (
          if n >= 2 && rhs.[0] = '[' && rhs.[n - 1] = ']' then
            let body = String.trim (String.sub rhs 1 (n - 2)) in
            let parts =
              if body = "" then [] else String.split_on_char ',' body
            in
            let vs = List.map int_of parts in
            if idx <> None then
              Error (s ^ ": a list is assigned to a whole array")
            else if List.mem None vs then Error (s ^ ": expected integers")
            else Ok (x, List.mapi (fun k v -> (k, Option.get v)) vs)
          else
            match int_of rhs with
            | Some v -> Ok (x, [ (Option.value idx ~default:0, v) ])
            | None -> Error (s ^ ": expected an integer")))

let run args max_steps trace seed_opt unsafe (opts : Prove.opts) =
  (* FILE... PROC [INPUT...]: the files are the leading .repeat and .qda.md
     arguments *)
  let is_file a = Filename.check_suffix a ".repeat" || Parse.is_input_file a in
  let rec span = function
    | a :: rest when is_file a ->
        let fs, r = span rest in
        (a :: fs, r)
    | r -> ([], r)
  in
  match span args with
  | _ when unsafe && opts <> Prove.no_opts ->
      `Error
        ( true,
          "with --unsafe nothing is verified: "
          ^ List.hd (Prove.args_of opts)
          ^ " is not used" )
  | [], _ -> `Error (true, "no program (.repeat or .qda.md) given")
  | _, [] -> `Error (true, "no procedure given")
  | files, proc :: inputs -> (
      (* linked and verified first (cyclist qda link): only a program VERIFIED
     runs (the verdict FAILURE ends the run with the exit status of cyclist
     qda link: 1, or 2 after an error); with --unsafe only linked, without
     a report *)
      match
        if unsafe then (
          try Link.linked_program files
          with Link.Link_error m | Parse.Parse_error m ->
            prerr_endline ("error: " ^ m);
            exit 2)
        else
          (* the options of cyclist qda prove are those of the linking *)
          let silent = opts.silent in
          Prove.setup opts;
          let saved =
            if silent then (
              flush_all ();
              Some (Unix.dup Unix.stdout, Unix.dup Unix.stderr))
            else None
          in
          if silent then Prove.silence ();
          let result = Link.link ~opts files in
          Option.iter
            (fun (o, e) ->
              flush_all ();
              Unix.dup2 o Unix.stdout;
              Unix.dup2 e Unix.stderr;
              Unix.close o;
              Unix.close e)
            saved;
          match result with
          | Ok (prog, true) -> prog
          | Ok (_, false) ->
              if not silent then
                prerr_endline
                  "cyclist: not run (--unsafe runs it without verification)";
              exit 1
          | Error _ ->
              if not silent then prerr_endline "cyclist: not run";
              exit 2
      with
      | prog -> (
          match Program.find_proc_by_name prog proc with
          | None ->
              `Error
                ( false,
                  Printf.sprintf "%s: no procedure %s with a body"
                    (String.concat ", " files) proc )
          | Some p -> (
              let rec collect acc = function
                | [] -> Ok (List.rev acc)
                | s :: rest -> (
                    match parse_input s with
                    | Ok i -> collect (i :: acc) rest
                    | Error e -> Error e)
              in
              match collect [] inputs with
              | Error e -> `Error (false, e)
              | Ok ins ->
                  let input = Hashtbl.create 16 in
                  List.iter
                    (fun (x, kvs) ->
                      List.iter
                        (fun (k, v) -> Hashtbl.replace input (x, k) v)
                        kvs)
                    ins;
                  (* the entry eps.0 has the input, and 0 elsewhere; the other
                 values are arbitrary (as in the semantics): the locals at
                 the entry of a called frame, the parameters of extern
                 procedures at their return. They are a function of the
                 state, the variable and the index, by the seed (shown, and
                 --seed for the same run). *)
                  let salt =
                    match seed_opt with
                    | Some n -> n
                    | None ->
                        Random.self_init ();
                        Random.bits ()
                  in
                  let arbitrary w x k =
                    (Hashtbl.hash (salt, w, x, k) mod 201) - 100
                  in
                  let seed w x k =
                    if w = [ L 0 ] then
                      Option.value (Hashtbl.find_opt input (x, k)) ~default:0
                    else arbitrary w x k
                  in
                  let nu_eps =
                    { Exec.arrays = Exec.SM.empty; default = (fun _ _ -> 0) }
                  in
                  Printf.printf "seed %d\n" salt;
                  let ex =
                    try Exec.run ~max_steps prog ~tar0:p.id ~nu_eps ~seed
                    with Exec.Overflow w ->
                      flush_all ();
                      Printf.eprintf
                        "cyclist: integer overflow at state %s: the value is \
                         outside the 63-bit integers of the interpreter (the \
                         proofs are about unbounded integers)\n"
                        (Exec.string_of_word w);
                      exit 2
                  in
                  let steps = List.length ex.states - 1 in
                  let show w = Exec.string_of_word w in
                  if trace then
                    List.iter
                      (fun w ->
                        let what =
                          match Exec.split_last w with
                          | Some (s, L i) -> (
                              let f =
                                Program.find_proc prog (Exec.tar_of ex s)
                              in
                              match Program.stmt_at f i with
                              | Some st ->
                                  Printf.sprintf "%s[%s]  %s" f.name
                                    (Program.label f i)
                                    (Program.string_of_stmt ~names:prog.names st)
                              | None when i > 0 ->
                                  Printf.sprintf "%s[#]  end" f.name
                              | None -> Printf.sprintf "%s[0]  extern" f.name)
                          | Some (s, Dollar) ->
                              Printf.sprintf "%s[$]  repeat"
                                (Program.find_proc prog (Exec.tar_of ex s)).name
                          | _ -> ""
                        in
                        Printf.printf "%-24s %s\n" (show w) what)
                      ex.states;
                  if not ex.terminated then (
                    Printf.printf "%s: no return within %d steps\n" proc
                      max_steps;
                    `Ok ())
                  else
                    let last = List.nth ex.states steps in
                    let m = Exec.mem_at ex last in
                    Printf.printf "%s: returned after %d steps (state %s)\n"
                      proc steps (show last);
                    (* the variables of the frame: the parameters of PROC (in
                   their order), then the other inputs and those set *)
                    let others =
                      List.sort_uniq compare
                        (List.map fst ins
                        @ List.map fst (Exec.SM.bindings m.arrays))
                      |> List.filter (fun x -> not (List.mem x p.params))
                    in
                    let names = p.params @ others in
                    List.iter
                      (fun x ->
                        let idx =
                          List.sort_uniq compare
                            ((match Exec.SM.find_opt x m.arrays with
                               | Some a -> List.map fst (Exec.IM.bindings a)
                               | None -> [])
                            @ List.concat_map
                                (fun (y, kvs) ->
                                  if y = x then List.map fst kvs else [])
                                ins)
                        in
                        match idx with
                        | [] | [ 0 ] ->
                            Printf.printf "  %s = %d\n" x (Exec.get m x 0)
                        | _ ->
                            let lo = List.hd idx
                            and hi = List.nth idx (List.length idx - 1) in
                            if List.length idx = hi - lo + 1 && lo = 0 then
                              Printf.printf "  %s = [%s]\n" x
                                (String.concat ", "
                                   (List.map
                                      (fun k -> string_of_int (Exec.get m x k))
                                      idx))
                            else
                              List.iter
                                (fun k ->
                                  Printf.printf "  %s[%d] = %d\n" x k
                                    (Exec.get m x k))
                                idx)
                      names;
                    `Ok ())))

let cmd =
  let file =
    Arg.(
      required
      & pos 0 (some file) None
      & info [] ~docv:"FILE"
          ~doc:
            "A Repeat_arr program (.repeat), or an input file (.qda.md) for \
             its program.")
  in
  let args =
    Arg.(
      value & pos_right 0 string []
      & info [] ~docv:"ARG"
          ~doc:
            "More programs (.repeat) or input files (.qda.md), linked with \
             $(i,FILE) as by $(b,cyclist qda link), then the procedure \
             $(i,PROC) to run and its input at the entry, each $(b,x=5), \
             $(b,a[3]=7) or $(b,a=[3,1,2]); every other value of $(i,PROC) is \
             0.")
  in
  let steps =
    Arg.(
      value & opt int 100000
      & info [ "steps" ] ~docv:"N"
          ~doc:"The maximal number of steps of the execution.")
  in
  let trace =
    Arg.(
      value & flag
      & info [ "run-trace" ]
          ~doc:"Print every state of the execution with its line.")
  in
  let seed =
    Arg.(
      value
      & opt (some int) None
      & info [ "seed" ] ~docv:"N"
          ~doc:
            "The seed of the arbitrary values (printed at the start), to \
             repeat a run.")
  in
  let unsafe =
    Arg.(
      value & flag
      & info [ "unsafe" ]
          ~doc:
            "Only link the files, without verification and without the report \
             of $(b,cyclist qda link), and run the program.")
  in
  Cmd.v
    (Cmd.info "run"
       ~exits:
         (Prove.exits
            ~ok:
              "when the program was verified and run (also if it does not \
               return within the steps)."
            ~failure:
              "with the verdict FAILURE of the linking: the program is not run.")
       ~doc:
         "Run a procedure of a Repeat_arr program on a concrete input and \
          print its memory at the return."
       ~man:
         [
           `S Manpage.s_description;
           `P
             "Runs the procedure $(i,PROC) of the program $(i,FILE) and prints \
              the memory of its frame at the return. The values of $(i,PROC) \
              at its entry are the input, and 0 elsewhere; the other values \
              are arbitrary (between -100 and 100), as in the semantics: the \
              locals at the entry of a called frame, the parameters of extern \
              procedures at their return.";
           `P
             "The files are linked and the program verified first, as by \
              $(b,cyclist qda link): only a program that is VERIFIED runs. \
              With $(b,--unsafe), the files are only linked (no report, no \
              verification).";
           `S Manpage.s_options;
           `P
             "The options of $(b,cyclist qda link) (see $(b,cyclist qda link \
              --help)) are those of its linking; with $(b,--unsafe), one given \
              is a usage error.";
         ])
    Term.(
      ret
        (const (fun f a -> run (f :: a))
        $ file $ args $ steps $ trace $ seed $ unsafe
        $ Prove.opts_term ~hidden:true))
