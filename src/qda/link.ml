(* The command "cyclist qda link": links the programs of .repeat files, the
   programs that .qda.md files name and those of the files they read by
   use_proved, checks that they fit together, and verifies the linked
   program:

   1. every declaration of a procedure has the same parameters;
   2. a procedure has a body in one file only, the file where its fn is
      written (a file included, linked or given twice counts once), and a
      predicate of a file read is defined in one file only (its assumptions
      are about one interpretation then, in every file);
   3. the input files given and the files they read by use_proved are
      proved, with the checksum of their present contents, and the code of
      their programs is the code of the linked program;
   4. every assumption of these files is discharged: by a main assertion
      of the same name in a file proved that reads it (assert NAME;), or
      proved from their main assertions (not the helpers) by a proof that
      does not depend on the program (all procedures unknown code), from
      assertions that do not rest on the assumption themselves.

   Then every assertion of these files holds for the linked program
   (VERIFIED, the words of the verdict as in cyclist qda prove). "cyclist
   qda run" links first. *)

open Cmdliner
open Ast

(* ------------------------------------------------------------------------- *)
(* Procedure numbers                                                         *)
(* ------------------------------------------------------------------------- *)

(* a formula of one program for another one: each procedure number in
   &tar == F renamed by [g] *)
let is_tar = function Tar | LocTar _ | AtT (_, Tar) -> true | _ -> false

let rec rn_t g t =
  let r = rn_t g in
  match t with
  | Num _ | LV _ | Tar | LocTar _ -> t
  | Var (x, i) -> Var (x, r i)
  | AtT (s, u) -> AtT (s, r u)
  | Loc (s, x, i) -> Loc (s, x, r i)
  | Add (a, b) -> Add (r a, r b)
  | Sub (a, b) -> Sub (r a, r b)
  | Mul (a, b) -> Mul (r a, r b)
  | Div (a, b) -> Div (r a, r b)
  | Mod (a, b) -> Mod (r a, r b)
  | Abs a -> Abs (r a)
  | Neg a -> Neg (r a)
  | Cond f -> Cond (rn_f g f)
  | Ite (f, a, b) -> Ite (rn_f g f, r a, r b)
  | Sel (d, i) -> Sel (rn_d g d, r i)

and rn_d g = function
  | DCur x -> DCur x
  | DAt (s, x) -> DAt (s, x)
  | DUpd (d, i, v) -> DUpd (rn_d g d, rn_t g i, rn_t g v)

and rn_f g f =
  let r = rn_f g and t = rn_t g in
  match f with
  | Cmp (Eq, a, Num n) when is_tar a -> Cmp (Eq, a, Num (g n))
  | Cmp (Eq, Num n, b) when is_tar b -> Cmp (Eq, Num (g n), b)
  | Cmp (op, a, b) -> Cmp (op, t a, t b)
  | Tru | Fls | Nom _ | Meta _ -> f
  | Not a -> Not (r a)
  | And (a, b) -> And (r a, r b)
  | Or (a, b) -> Or (r a, r b)
  | Imp (a, b) -> Imp (r a, r b)
  | Iff (a, b) -> Iff (r a, r b)
  | At (s, a) -> At (s, r a)
  | ExB (rl, x, a) -> ExB (rl, x, r a)
  | AllB (rl, x, a) -> AllB (rl, x, r a)
  | ExI (x, a) -> ExI (x, r a)
  | AllI (x, a) -> AllI (x, r a)
  | Dia (rl, a) -> Dia (rl, r a)
  | Box (rl, a) -> Box (rl, r a)
  | Perm (d1, d2, a, b) -> Perm (rn_d g d1, rn_d g d2, t a, t b)
  | Pred (r, ts) -> Pred (r, List.map t ts)

(* ------------------------------------------------------------------------- *)
(* The files                                                                 *)
(* ------------------------------------------------------------------------- *)

exception Link_error of string

let canon f = try Unix.realpath f with Unix.Unix_error _ -> f

(* an input file given or read by use_proved: its path (as given, or
   relative to the file that reads it), the input parsed, the files it reads
   (canonical), and for a file read (not given) the first file that reads
   it, and its checksum before it was parsed (None: not computable) *)
type file = {
  path : string;
  key : string;
  inp : Parse.input;
  reads : string list;
  reader : string option;
  sum : string option;
}

let sum_of path =
  try Some (Parse.file_sum path)
  with Parse.Parse_error _ | Sys_error _ -> None

(* a file in the report: its name, without the directories *)
let nm = Filename.basename

(* the input files given and those they read, each once *)
let reached (given : string list) : file list =
  let files = ref [] in
  let rec visit reader path =
    let key = canon path in
    if not (List.exists (fun f -> f.key = key) !files) then (
      let sum = sum_of path in
      let inp =
        try Parse.parse_input_file path
        with Parse.Parse_error m -> raise (Link_error m)
      in
      let rel g = Parse.relative_to path g in
      let reads = List.map rel inp.files_read in
      files :=
        !files
        @ [ { path; key; inp; reads = List.map canon reads; reader; sum } ];
      List.iter (visit (Some path)) reads)
  in
  List.iter (visit None) given;
  (* a predicate defined in one file only *)
  List.iter
    (fun f ->
      List.iter
        (fun r ->
          match
            List.find_opt
              (fun g -> g.key <> f.key && List.mem r g.inp.defined_predicates)
              !files
          with
          | Some g ->
              raise
                (Link_error
                   (Printf.sprintf "%s is defined in two files: %s and %s" r
                      (nm g.path) (nm f.path)))
          | None -> ())
        f.inp.defined_predicates)
    !files;
  let keys = List.map canon given in
  List.map
    (fun f -> if List.mem f.key keys then { f with reader = None } else f)
    !files

(* ------------------------------------------------------------------------- *)
(* Assumptions and assertions                                                *)
(* ------------------------------------------------------------------------- *)

(* an assumption or assertion of a file (its own, not one read) *)
type item = {
  file : file;
  name : string;
  form : form;
  assumption : bool;
  helper : bool;
  using : string list;
}

let own (f : file) =
  List.filter_map
    (fun (g : Parse.goal) ->
      if g.gassume && g.gfile <> None then None
      else
        Some
          {
            file = f;
            name = g.gname;
            form = g.gform;
            assumption = g.gassume;
            helper = g.ghelper;
            using = g.gusing;
          })
    f.inp.goals

(* the files that [f] reads, directly or not (without [f]) *)
let closure (files : file list) (f : file) =
  let rec go seen = function
    | [] -> seen
    | k :: rest when List.mem k seen -> go seen rest
    | k :: rest -> (
        match List.find_opt (fun g -> g.key = k) files with
        | Some g -> go (k :: seen) (g.reads @ rest)
        | None -> go (k :: seen) rest)
  in
  List.filter (( <> ) f.key) (go [] f.reads)

(* the assumptions that the assertion [a] rests on: those its by names,
   directly or through assertions (of its file or of the files read) *)
let rests_on (files : file list) (items : item list) (a : item) : item list =
  let resolve (f : file) n =
    match List.find_opt (fun i -> i.file.key = f.key && i.name = n) items with
    | Some i -> Some i
    | None ->
        let c = closure files f in
        List.find_opt (fun i -> List.mem i.file.key c && i.name = n) items
  in
  let named (i : item) =
    List.filter_map (resolve i.file) (List.filter (( <> ) i.name) i.using)
  in
  Parse.rests_on
    (fun (i : item) -> if i.assumption then None else Some (named i))
    (named a)

(* ------------------------------------------------------------------------- *)
(* Linking                                                                   *)
(* ------------------------------------------------------------------------- *)

(* the runs of [link] in this process: the names of the formulas given to
   the prover are new in each *)
let runs = ref 0

(* the files given (a file given twice counts once), the programs they
   name, the input files reached, and the programs of the files read that
   are not given, each with the file that names it (one that a code file
   includes too counts once, Parse) *)
let code_files (files : string list) =
  let program f =
    if Parse.is_input_file f then
      match Parse.program_files_of f with
      | [] -> raise (Link_error (f ^ ": names no program"))
      | ps -> ps
    else if Filename.check_suffix f ".repeat" then [ f ]
    else raise (Link_error (f ^ ": expected a .qda.md or .repeat file"))
  in
  let files =
    List.fold_left
      (fun acc f ->
        if List.exists (fun g -> canon g = canon f) acc then acc
        else acc @ [ f ])
      [] files
  in
  let ps = List.map program files in
  let rfiles =
    try Ok (reached (List.filter Parse.is_input_file files))
    with Link_error m -> Error m
  in
  let read_code =
    match rfiles with
    | Error _ -> []
    | Ok fs ->
        List.fold_left
          (fun acc f ->
            acc
            @ List.filter_map
                (fun p ->
                  if
                    List.exists
                      (fun q -> canon q = canon p)
                      (List.concat ps @ List.map fst acc)
                  then None
                  else Some (p, f))
                f.inp.program_files)
          [] fs
  in
  (files, ps, rfiles, read_code)

(** The program of [files] linked, without a report and without verification
    (cyclist qda run --unsafe); an error raises [Link_error] or
    [Parse.Parse_error]. *)
let linked_program (files : string list) : Program.program =
  let _, ps, rfiles, read_code = code_files files in
  (match rfiles with Error m -> raise (Link_error m) | Ok _ -> ());
  Parse.parse_program_files (List.concat ps @ List.map fst read_code)

(* --prove-recursive: the input files given and those they read whose proof is
   missing or outdated, each proved by a run of cyclist qda prove of its own,
   the files read first *)

(** Links the programs of [files] (.repeat, or .qda.md for the program it names,
    and the programs of the files read), prints the report, and gives the linked
    program and whether it is verified (the verdict VERIFIED, else FAILURE). *)
let prove_first (o : Prove.opts) (files : string list) =
  let fs = reached (List.filter Parse.is_input_file files) in
  let visited = ref [] and ran = ref false in
  let rec visit (f : file) =
    if not (List.mem f.key !visited) then (
      visited := f.key :: !visited;
      List.iter
        (fun k -> Option.iter visit (List.find_opt (fun g -> g.key = k) fs))
        f.reads;
      if Parse.not_verified f.path <> None then (
        ran := true;
        Printf.printf "...proving %s\n%!" (nm f.path);
        let args =
          [ Sys.executable_name; "qda"; "prove" ]
          @ Prove.args_of { o with prove_recursive = false }
          @ [ f.path ]
        in
        let pid =
          Unix.create_process Sys.executable_name (Array.of_list args)
            Unix.stdin Unix.stdout Unix.stderr
        in
        ignore (Unix.waitpid [] pid)))
  in
  List.iter visit fs;
  if !ran then print_endline "...linking"

let rec link ?(opts = Prove.no_opts) (files : string list) :
    (Program.program * bool, string) result =
  (* every report ends with a verdict: an error that ends the linking is
     reported above a FAILURE *)
  match
    if opts.prove_recursive then prove_first opts files;
    link_files opts files
  with
  | r -> Ok r
  | exception (Link_error m | Parse.Parse_error m) ->
      Prove.error m;
      Error m

and link_files (opts : Prove.opts) (files : string list) :
    Program.program * bool =
  let files, ps, rfiles, read_code = code_files files in
  (* 1, 2: the code files linked, listed first, each once: the program of an
     input file given or read (its code is verified there), or a .repeat
     file given that no input file reached names (its source lacks specs) *)
  let named p =
    match rfiles with
    | Ok fs ->
        List.find_opt
          (fun g ->
            List.exists (fun q -> canon q = canon p) g.inp.program_files)
          fs
    | Error _ -> None
  in
  let listed = ref [] in
  let no_specs =
    List.filter_map
      (fun (f, p) ->
        if List.mem (canon p) !listed then None
        else (
          listed := canon p :: !listed;
          match (Parse.is_input_file f, named p) with
          | true, _ ->
              Prove.status `Ok (nm p) ("specified by " ^ nm f) [];
              None
          | false, Some g ->
              Prove.status `Ok (nm p) ("specified by " ^ nm g.path) [];
              None
          | false, None ->
              Prove.status `Fail (nm p) "no specs" [ "provide .qda.md file" ];
              Some p))
      (List.concat
         (List.map2 (fun f ps -> List.map (fun p -> (f, p)) ps) files ps))
  in
  List.iter
    (fun (p, f) -> Prove.status `Ok (nm p) ("specified by " ^ nm f.path) [])
    read_code;
  let rfiles =
    match rfiles with Ok fs -> fs | Error m -> raise (Link_error m)
  in
  let ps = List.concat ps @ List.map fst read_code in
  let prog = Parse.parse_program_files ps in
  let alone = List.map (fun p -> (p, Parse.parse_program_files [ p ])) ps in
  (* a procedure declared extern and implemented nowhere: the program is
     not complete (with the first code file that declares it) *)
  let missing =
    List.map
      (fun (q : Program.proc) ->
        let decl =
          List.find_map
            (fun (p, (pr : Program.program)) ->
              if
                List.exists
                  (fun (r : Program.proc) -> r.name = q.name)
                  pr.externs
              then Some p
              else None)
            alone
        in
        Prove.status `Fail q.name "no code"
          [ "declared in " ^ nm (Option.value decl ~default:"?") ];
        q.name)
      prog.externs
  in
  (* 3: proved, and about the code linked *)
  let unproved =
    List.filter_map
      (fun f ->
        let why = Parse.not_verified f.path in
        Prove.proof_line
          ~notes:
            (match f.reader with Some r -> [ "read by " ^ nm r ] | None -> [])
          (nm f.path) why;
        Option.map (fun (w, _) -> nm f.path ^ ": " ^ w) why)
      rfiles
  in
  (* 4: the assumptions discharged, with every procedure unknown code: the
     procedures of the linked program and of the files *)
  let decls = ref [] in
  let declare (q : Program.proc) =
    if not (List.mem_assoc q.name !decls) then
      decls := !decls @ [ (q.name, q.params) ]
  in
  List.iter declare (prog.procs @ prog.externs);
  List.iter
    (fun f -> List.iter declare (f.inp.program.procs @ f.inp.program.externs))
    rfiles;
  let unknown =
    Parse.build_program "<linked program, as unknown code>" [] !decls
  in
  let proc_name (i : item) n =
    List.find_map
      (fun (x, k) -> if k = n then Some x else None)
      i.file.inp.program.names
  in
  let renamed (i : item) =
    rn_f
      (fun n ->
        match proc_name i n with
        | Some x -> List.assoc x unknown.names
        | None -> n)
      i.form
  in
  let items = List.concat_map own rfiles in
  let assumptions = List.filter (fun i -> i.assumption) items in
  (* the main assertions of the files proved discharge assumptions (others
     are not used; a helper only through the main assertions that rest on
     it) *)
  let proved (i : item) = Parse.not_verified i.file.path = None in
  let n_proved =
    List.length (List.filter (fun i -> (not i.assumption) && proved i) items)
  in
  let assertions =
    List.filter_map
      (fun i ->
        if i.assumption || i.helper || not (proved i) then None
        else Some (i, rests_on rfiles items i))
      items
  in
  (* unique names for the prover; the files are numbered *)
  let index (f : file) =
    let rec go k = function
      | [] -> 0
      | g :: r -> if g.key = f.key then k else go (k + 1) r
    in
    go 0 rfiles
  in
  incr runs;
  let uname (i : item) =
    Printf.sprintf "%s/%d.%d" i.name !runs (index i.file)
  in
  (* what a proof used: the names of each file *)
  let by_names (l : item list) =
    let paths =
      List.fold_left
        (fun acc (i : item) ->
          if List.mem i.file.path acc then acc else acc @ [ i.file.path ])
        [] l
    in
    String.concat "; "
      (List.map
         (fun p ->
           String.concat ", "
             (List.filter_map
                (fun (i : item) ->
                  if i.file.path = p then Some i.name else None)
                l)
           ^ " of " ^ nm p)
         paths)
  in
  let discharged = ref [] in
  let last = Hashtbl.create 16 in
  let subject (u : item) = u.name ^ " of " ^ nm u.file.path in
  (* an assumption that a file proved proves (assert n;, with the formula of
     the assumption, also where it defines the predicates of the
     assumption): discharged by that assertion once all it rests on is
     discharged (so not by one that rests on the assumption) *)
  let by_instance () =
    List.fold_left
      (fun progress (u : item) ->
        if List.memq u !discharged then progress
        else
          match
            List.find_opt
              (fun ((a : item), on) ->
                a.name = u.name && a.file.key <> u.file.key
                && List.mem u.file.key (closure rfiles a.file)
                && List.for_all (fun v -> List.memq v !discharged) on)
              assertions
          with
          | Some (a, _) ->
              Prove.status `Ok (subject u) "discharged"
                [ "by " ^ a.name ^ " of " ^ nm a.file.path ];
              discharged := u :: !discharged;
              true
          | None -> progress)
      false assumptions
  in
  let rec instances () = if by_instance () then instances () in
  instances ();
  if List.exists (fun u -> not (List.memq u !discharged)) assumptions then (
    Kernel.prog := unknown;
    Smt.predicates :=
      List.sort_uniq compare
        (List.concat_map (fun f -> f.inp.predicates) rfiles);
    (try ignore (Derived.check_fixed ())
     with Kernel.Inapplicable m ->
       raise (Link_error ("a derived rule is not justified: " ^ m)));
    let attempt = ref 0 in
    (* rounds: each with the assertions that rest only on what is
       discharged, and what is discharged; the proofs of a round (with
       --jobs at the same time) are made as those of assertions *)
    let rec round () =
      let usable =
        List.filter_map
          (fun (a, on) ->
            if List.for_all (fun u -> List.memq u !discharged) on then Some a
            else None)
          assertions
        @ !discharged
      in
      let hyps = List.map (fun i -> (uname i, renamed i)) usable in
      let todo =
        List.filter (fun u -> not (List.memq u !discharged)) assumptions
      in
      let numbered =
        List.map
          (fun u ->
            incr attempt;
            (u, !attempt))
          todo
      in
      let results =
        Prove.parallel_map
          (Option.value ~default:1 opts.jobs)
          (fun (u, k) ->
            Prove.proves_from opts hyps ~shown:u.name
              (Printf.sprintf "%s?%d" (uname u) k)
              (renamed u))
          numbered
      in
      let progress =
        List.fold_left2
          (fun progress u (kind, c, used, derivation) ->
            Hashtbl.replace last (u.name, u.file.key) (kind, c);
            match kind with
            | `Proved ->
                let by =
                  List.filter (fun i -> List.mem (uname i) used) usable
                in
                Prove.status `Ok (subject u) "discharged"
                  [
                    Prove.cost_text c false;
                    (if by = [] then "valid" else "by " ^ by_names by);
                  ];
                print_string derivation;
                discharged := u :: !discharged;
                true
            | _ -> progress)
          false todo results
      in
      let progress =
        progress
        &&
        (instances ();
         true)
      in
      if progress then round ()
    in
    round ());
  let remaining =
    List.filter (fun u -> not (List.memq u !discharged)) assumptions
  in
  (* an assumption not discharged: the outcome of its last proof *)
  List.iter
    (fun u ->
      match Hashtbl.find_opt last (u.name, u.file.key) with
      | Some (`Timed_out, c) ->
          Prove.status `Fail (subject u) "timeout" [ Prove.cost_text c false ]
      | Some (_, c) ->
          Prove.status `Fail (subject u) "not discharged"
            [ Prove.cost_text c true ]
      | None -> Prove.status `Fail (subject u) "not discharged" [])
    remaining;
  (* the verdict, in the words of cyclist qda prove: VERIFIED, else
     FAILURE *)
  let counts =
    String.concat ", "
      (List.filter_map
         (fun (n, w) ->
           if n > 0 then Some (Printf.sprintf "%d %s" n w) else None)
         [ (n_proved, "proved"); (List.length !discharged, "discharged") ])
  in
  let left = List.map (fun u -> u.name) remaining in
  (* the files as parsed are those whose records were read: their
     checksums are the same as before they were parsed *)
  let changed =
    List.filter_map
      (fun f ->
        let now = sum_of f.path in
        if now = None || now <> f.sum then
          Some (nm f.path ^ ": changed during the link")
        else None)
      rfiles
  in
  let why =
    (match List.length no_specs with
      | 0 -> []
      | n -> [ Printf.sprintf "%d without specs" n ])
    @ (match List.length missing with
      | 0 -> []
      | n -> [ Printf.sprintf "%d without code" n ])
    @ unproved @ changed
    @ if left = [] then [] else [ "not discharged: " ^ Prove.some_names left ]
  in
  Prove.verdict (if why = [] then "VERIFIED" else "FAILURE") (counts :: why);
  Prove.print_stats ();
  (prog, why = [])

let cmd =
  let files =
    Arg.(
      non_empty & pos_all file []
      & info [] ~docv:"FILE"
          ~doc:
            "A program (.repeat) or an input file (.qda.md) whose program is \
             linked.")
  in
  Cmd.v
    (Cmd.info "link"
       ~exits:
         (Prove.exits ~ok:"with the verdict VERIFIED."
            ~failure:"with the verdict FAILURE.")
       ~doc:
         "Link programs, check that they fit together, and verify the linked \
          program."
       ~man:
         [
           `S Manpage.s_description;
           `P
             "Links the programs (.repeat), given directly or by the input \
              files (.qda.md) that name them, and the programs of the files \
              these read by use_proved: a procedure extern in one has the body \
              of another. Every declaration of a procedure must have the same \
              parameters, every procedure has a body (an extern procedure \
              implemented nowhere has no code: a missing implementation), in \
              one file only, the file where its fn is written (a file \
              included, linked or given twice counts once).";
           `P
             "The input files given and the files they read by use_proved must \
              be proved (with the checksum of their present contents) and \
              about the code linked. Every assumption of these files must be \
              discharged: by a main assertion of the same name in a file \
              proved that reads it (assert NAME;), or proved from their main \
              assertions (not the helpers) with every procedure unknown code, \
              from assertions that do not rest on the assumption. Then the \
              linked program is VERIFIED: every assertion of these files holds \
              for it. Otherwise the verdict is FAILURE: with a source \
              (.repeat) given that lacks specs (no input file reached names \
              it), an input file not proved, or an assumption left. The exit \
              status is 0 with VERIFIED, 1 with FAILURE, and 2 with an error \
              (a file not accepted or not linked).";
           `S Manpage.s_options;
           `P
             "The options of $(b,cyclist qda prove) (see $(b,cyclist qda prove \
              --help)). The proofs that discharge the assumptions are made \
              with them, as those of assertions (without a program). With \
              $(b,--prove-recursive), the input files given and the files they \
              read whose proof is missing or outdated are proved first, each \
              by a run of $(b,cyclist qda prove) with these options, the files \
              read first.";
         ])
    Term.(
      ret
        (const (fun (opts : Prove.opts) files ->
             if opts.silent then Prove.silence ();
             Prove.setup opts;
             match link ~opts files with
             | Error _ -> exit 2
             | Ok (_, false) -> exit 1
             | Ok (_, true) -> `Ok ())
        $ Prove.opts_term ~hidden:true
        $ files))
