(* The command "cyclist qda run": runs a Repeat_arr program on a concrete
   input with the semantics of Exec (Table 1 of [1]). *)

open Cmdliner
open Ast

(* an input: x=5 (x[0]), a[3]=7, or a=[3,1,2] (a[0], a[1], a[2]) *)
let parse_input (s : string) : (string * (int * int) list, string) result =
  let int_of s = int_of_string_opt (String.trim s) in
  match String.index_opt s '=' with
  | None -> Error (s ^ ": expected x=v, x[i]=v or x=[v0,v1,...]")
  | Some i -> (
      let lhs = String.trim (String.sub s 0 i) and rhs = String.trim (String.sub s (i + 1) (String.length s - i - 1)) in
      let n = String.length rhs in
      let target =
        match String.index_opt lhs '[' with
        | Some j when lhs.[String.length lhs - 1] = ']' ->
            Option.map (fun k -> (String.sub lhs 0 j, Some k)) (int_of (String.sub lhs (j + 1) (String.length lhs - j - 2)))
        | Some _ -> None
        | None -> Some (lhs, None)
      in
      match target with
      | None -> Error (s ^ ": malformed index")
      | Some (x, idx) -> (
          if n >= 2 && rhs.[0] = '[' && rhs.[n - 1] = ']' then
            let body = String.trim (String.sub rhs 1 (n - 2)) in
            let parts = if body = "" then [] else String.split_on_char ',' body in
            let vs = List.map int_of parts in
            if idx <> None then Error (s ^ ": a list is assigned to a whole array")
            else if List.mem None vs then Error (s ^ ": expected integers")
            else Ok (x, List.mapi (fun k v -> (k, Option.get v)) vs)
          else
            match int_of rhs with
            | Some v -> Ok (x, [ (Option.value idx ~default:0, v) ])
            | None -> Error (s ^ ": expected an integer"))
      )

let run file proc inputs max_steps trace =
  match Parse.parse_program_file file with
  | exception Parse.Parse_error msg -> `Error (false, msg)
  | prog -> (
      match Program.find_proc_by_name prog proc with
      | None -> `Error (false, Printf.sprintf "%s: no procedure %s with a body" file proc)
      | Some p -> (
          let rec collect acc = function
            | [] -> Ok (List.rev acc)
            | s :: rest -> ( match parse_input s with Ok i -> collect (i :: acc) rest | Error e -> Error e)
          in
          match collect [] inputs with
          | Error e -> `Error (false, e)
          | Ok ins ->
              let input = Hashtbl.create 16 in
              List.iter (fun (x, kvs) -> List.iter (fun (k, v) -> Hashtbl.replace input (x, k) v) kvs) ins;
              (* the entry eps.0 has the input; everything else is 0, also
                 the parameters of extern procedures at their return *)
              let seed w x k = if w = [ L 0 ] then Option.value (Hashtbl.find_opt input (x, k)) ~default:0 else 0 in
              let nu_eps = { Exec.arrays = Exec.SM.empty; default = (fun _ _ -> 0) } in
              let ex = Exec.run ~max_steps prog ~tar0:p.id ~nu_eps ~seed in
              let steps = List.length ex.states - 1 in
              if trace then
                List.iter
                  (fun w ->
                    let what =
                      match Exec.split_last w with
                      | Some (s, L i) -> (
                          let f = Program.find_proc prog (Exec.tar_of ex s) in
                          match Program.stmt_at f i with
                          | Some st -> Printf.sprintf "%s[%d]  %s" f.name i (Program.string_of_stmt ~names:prog.names st)
                          | None -> Printf.sprintf "%s[%d]  end" f.name i)
                      | _ -> ""
                    in
                    Printf.printf "%-24s %s\n" (Exec.string_of_word w) what)
                  ex.states;
              if not ex.terminated then (
                Printf.printf "%s: no return within %d steps\n" proc max_steps;
                `Ok ())
              else (
                let last = List.nth ex.states steps in
                let m = Exec.mem_at ex last in
                Printf.printf "%s: returned after %d steps (state %s)\n" proc steps (Exec.string_of_word last);
                (* the variables of the frame: the inputs and those set *)
                let names =
                  List.sort_uniq compare (List.map fst ins @ List.map fst (Exec.SM.bindings m.arrays))
                in
                List.iter
                  (fun x ->
                    let idx =
                      List.sort_uniq compare
                        ((match Exec.SM.find_opt x m.arrays with Some a -> List.map fst (Exec.IM.bindings a) | None -> [])
                        @ List.concat_map (fun (y, kvs) -> if y = x then List.map fst kvs else []) ins)
                    in
                    match idx with
                    | [ 0 ] -> Printf.printf "  %s = %d\n" x (Exec.get m x 0)
                    | _ ->
                        let lo = List.hd idx and hi = List.nth idx (List.length idx - 1) in
                        if List.length idx = hi - lo + 1 && lo = 0 then
                          Printf.printf "  %s = [%s]\n" x (String.concat ", " (List.map (fun k -> string_of_int (Exec.get m x k)) idx))
                        else List.iter (fun k -> Printf.printf "  %s[%d] = %d\n" x k (Exec.get m x k)) idx)
                  names;
                `Ok ())))

let cmd =
  let file = Arg.(required & pos 0 (some file) None & info [] ~docv:"FILE" ~doc:"A Repeat_arr program (.repeat).") in
  let proc = Arg.(required & pos 1 (some string) None & info [] ~docv:"PROC" ~doc:"The procedure to run.") in
  let inputs =
    Arg.(
      value & pos_right 1 string []
      & info [] ~docv:"INPUT" ~doc:"The input at the entry of $(i,PROC): $(b,x=5), $(b,a[3]=7) or $(b,a=[3,1,2]); every other value is 0.")
  in
  let steps = Arg.(value & opt int 100000 & info [ "steps" ] ~docv:"N" ~doc:"The maximal number of steps.") in
  let trace = Arg.(value & flag & info [ "trace" ] ~doc:"Print every state of the execution with its line.") in
  Cmd.v
    (Cmd.info "run"
       ~doc:
         "Run a procedure of a Repeat_arr program on a concrete input (Table 1 of [1]) and print the memory of its frame \
          at the return. The parameters of extern procedures are 0 at their return.")
    Term.(ret (const run $ file $ proc $ inputs $ steps $ trace))
