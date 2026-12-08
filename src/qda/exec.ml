(* Executions of Repeat_arr programs (Def. 2.4, Table 1 of [1]) and evaluation of
   QDA formulas in an execution (Def. 3.2 of [1]).

   This is a testing aid, independent of the calculus: it runs a program on a
   concrete input and checks formulas on the resulting finite execution.
   Integer quantifiers range over the window [-bound, bound] only, so the
   evaluation of formulas with unbounded quantifiers is approximate.

   References [n] are those of src/qda/README.md. *)

open Ast
open Program

module IM = Map.Make (Int)
module SM = Map.Make (String)

type word = letter list

(** Memory: variable -> (index -> value), with a default for unset entries. *)
type mem = { arrays : int IM.t SM.t; default : string -> int -> int }

let get m x k =
  match SM.find_opt x m.arrays with
  | Some a -> ( match IM.find_opt k a with Some v -> v | None -> m.default x k)
  | None -> m.default x k

let set m x k v =
  let a =
    match SM.find_opt x m.arrays with
    | Some a -> a
    | None -> IM.empty
  in
  { m with arrays = SM.add x (IM.add k v a) m.arrays }

(** Copy the whole array [y] of [src] to variable [x] of [dst]. *)
let copy_array ~dst x ~src y =
  let a = match SM.find_opt y src.arrays with Some a -> a | None -> IM.empty in
  let d = src.default in
  { arrays = SM.add x a dst.arrays;
    default = (fun z k -> if z = x then d y k else dst.default z k) }

type execution = {
  states : word list;  (** the trace, in order *)
  tar : (word, int) Hashtbl.t;
  vals : (word, mem) Hashtbl.t;
  terminated : bool;
  prog : program;
}

(* expressions of programs *)
let string_of_word w = if w = [] then "eps" else String.concat "." (List.map string_of_letter w)

(* expressions of programs *)

let rec eval_e m = function
  | Num n -> n
  | Var (x, i) -> get m x (eval_e m i)
  | Add (a, b) -> eval_e m a + eval_e m b
  | Sub (a, b) -> eval_e m a - eval_e m b
  | Mul (a, b) -> eval_e m a * eval_e m b
  | Div (a, b) -> let y = eval_e m b in if y = 0 then 0 else ediv (eval_e m a) y
  | Mod (a, b) -> let y = eval_e m b in if y = 0 then 0 else emod (eval_e m a) y
  | Abs a -> abs (eval_e m a)
  | Neg a -> -eval_e m a
  | Cond c -> if eval_c m c then 1 else 0
  | Ite (c, a, b) -> if eval_c m c then eval_e m a else eval_e m b
  | t -> failwith ("not a program expression: " ^ string_of_term t)

and eval_c m = function
  | Cmp (Le, a, b) -> eval_e m a <= eval_e m b
  | Cmp (Lt, a, b) -> eval_e m a < eval_e m b
  | Cmp (Eq, a, b) -> eval_e m a = eval_e m b
  | Tru -> true
  | Fls -> false
  | Not c -> not (eval_c m c)
  | And (a, b) -> eval_c m a && eval_c m b
  | Or (a, b) -> eval_c m a || eval_c m b
  | Imp (a, b) -> (not (eval_c m a)) || eval_c m b
  | Iff (a, b) -> eval_c m a = eval_c m b
  | c -> failwith ("not a program condition: " ^ string_of_form c)

let rec split_last = function
  | [] -> None
  | [ x ] -> Some ([], x)
  | x :: r -> ( match split_last r with Some (p, l) -> Some (x :: p, l) | None -> None)

(** n_F of the frame [w] in the execution: the end of the body of F
    (Def. 2.2 of [1]). An extern procedure runs one step here, which gives
    its parameters arbitrary values (the seeds of its return state). *)
let n_frame prog tar w =
  match Hashtbl.find_opt tar w with
  | Some g when declared prog g -> Some (n_of (find_proc prog g))
  | Some _ -> Some 1
  | None -> None

(** Run the program from the input (the procedure tar0 of the frame eps,
    nu_eps, seeds) for at most [max_steps] steps (Table 1 of [1], with the
    main statement call tar0(), whose frame eps has the memory nu_eps).
    The state 0 starts with its seed, not with the memory of eps. A repeat
    in s.i calls the procedure of s with every variable passed by
    reference (doc/calculus.md). *)
let run ?(max_steps = 100000) (prog : program) ~(tar0 : int) ~(nu_eps : mem) ~(seed : word -> string -> int -> int) =
  let tar = Hashtbl.create 64 and vals = Hashtbl.create 1024 in
  let fresh w = { arrays = SM.empty; default = seed w } in
  Hashtbl.replace tar [] tar0;
  Hashtbl.replace vals [] nu_eps;
  let trace = ref [ [] ] in
  let n_at w = Option.get (n_frame prog tar w) in
  let rec loop w steps =
    if steps >= max_steps then false
    else
      let v = Hashtbl.find vals w in
      let next w' m = Hashtbl.replace vals w' m; trace := w' :: !trace; loop w' (steps + 1) in
      match split_last w with
      | None -> next [ L 0 ] (fresh [ L 0 ])
      | Some ([], L i) when i = n_at [] -> true
      | Some (s, L i) when i = n_at s -> (
          (* the end of the frame s = s'.j: return to s'.(j+1) (Table 1) *)
          match split_last s with
          | Some (s', L j) -> (
              let caller = Hashtbl.find vals s in
              let f = find_proc prog (Hashtbl.find tar s') in
              match stmt_at f j with
              | Some (Call (_, args)) ->
                  let hp = find_proc prog (Hashtbl.find tar s) in
                  let m = ref caller in
                  let rec back ps as_ =
                    match (ps, as_) with
                    | p :: ps, ByRef y :: as_ -> m := copy_array ~dst:!m y ~src:v p; back ps as_
                    | _ :: ps, _ :: as_ -> back ps as_
                    | _ -> ()
                  in
                  back hp.params args;
                  next (s' @ [ L (j + 1) ]) !m
              | Some Repeat -> next (s' @ [ L (j + 1) ]) v
              | _ -> failwith "return from a non-call")
          | Some (_, (Hash | Dollar)) | None -> failwith "ill-formed state")
      | Some (s, L i) when not (declared prog (Hashtbl.find tar s)) ->
          (* the step of an extern procedure (see n_frame) *)
          let r = s @ [ L (i + 1) ] in
          let ps = (find_proc prog (Hashtbl.find tar s)).params in
          let arrays = SM.filter (fun x _ -> not (List.mem x ps)) v.arrays in
          next r { arrays; default = (fun x k -> if List.mem x ps then seed r x k else v.default x k) }
      | Some (s, L i) -> (
          let f = find_proc prog (Hashtbl.find tar s) in
          match stmt_at f i with
          | None -> failwith ("no line " ^ string_of_int i)
          | Some (Call (h, args)) ->
              Hashtbl.replace tar w h;
              let hp = find_proc prog h in
              let m = ref (fresh (w @ [ L 0 ])) in
              List.iter2 (fun p a -> m := copy_array ~dst:!m p ~src:v (arg_var a)) hp.params args;
              next (w @ [ L 0 ]) !m
          | Some Repeat ->
              Hashtbl.replace tar w f.id;
              next (w @ [ L 0 ]) v
          | Some (Assign (x, e1, e2)) -> next (s @ [ L (i + 1) ]) (set v x (eval_e v e1) (eval_e v e2))
          | Some (IfRet c) -> if eval_c v c then next (s @ [ L (n_of f) ]) v else next (s @ [ L (i + 1) ]) v)
      | Some (_, (Hash | Dollar)) -> failwith "ill-formed state"
  in
  let terminated = loop [] 0 in
  { states = List.rev !trace; tar; vals; terminated; prog }

(* ------------------------------------------------------------------------- *)
(* Evaluation of QDA formulas (Def. 3.2 of [1])                             *)
(* ------------------------------------------------------------------------- *)

type env = { e_lv : (string * int) list; e_sv : (string * word) list }

let qbound = ref 32

(* tar(w), and a junk value -1 if w is not a frame (tar = F is false) *)
let tar_of ex w = try Hashtbl.find ex.tar w with Not_found -> -1

(* the procedure of the frame of w *)
let proc_of ex w = match split_last w with None -> -1 | Some (s, _) -> tar_of ex s

(* the word of a state term: # and $ after a frame w stand for n_F and
   n_F - 1 (F = tar(w), n_F >= 1 for $); otherwise for 0 and 1, one
   choice of the structure (doc/calculus.md), so that w.# and w.$ are no
   states *)
let state_of ex env tau =
  let b = match tau.base with Eps -> [] | SV v -> ( try List.assoc v env.e_sv with Not_found -> failwith ("unbound state variable " ^ v)) in
  List.fold_left
    (fun w a ->
      let n = n_frame ex.prog ex.tar w in
      w
      @ [
          (match (a, n) with
          | L i, _ -> L i
          | Hash, Some n -> L n
          | Hash, None -> L 0
          | Dollar, Some n when n >= 1 -> L (n - 1)
          | Dollar, _ -> L 1);
        ])
    b tau.path

let mem_at ex w = try Hashtbl.find ex.vals w with Not_found -> { arrays = SM.empty; default = (fun _ _ -> 0) }

let rec ev_t ex env u t =
  match t with
  | Num n -> n
  | Var (x, i) -> get (mem_at ex u) x (ev_t ex env u i)
  | LV k -> ( try List.assoc k env.e_lv with Not_found -> failwith ("unbound logic variable " ^ k))
  | Tar -> tar_of ex u
  | AtT (s, t) -> ev_t ex env (state_of ex env s) t
  | Loc (s, x, i) -> let w = state_of ex env s in get (mem_at ex w) x (ev_t ex env u i)
  | LocTar s -> tar_of ex (state_of ex env s)
  | Add (a, b) -> ev_t ex env u a + ev_t ex env u b
  | Sub (a, b) -> ev_t ex env u a - ev_t ex env u b
  | Mul (a, b) -> ev_t ex env u a * ev_t ex env u b
  | Div (a, b) -> let y = ev_t ex env u b in if y = 0 then 0 else ediv (ev_t ex env u a) y
  | Mod (a, b) -> let y = ev_t ex env u b in if y = 0 then 0 else emod (ev_t ex env u a) y
  | Abs a -> abs (ev_t ex env u a)
  | Neg a -> -ev_t ex env u a
  | Cond f -> if ev_f ex env u f then 1 else 0
  | Ite (f, a, b) -> if ev_f ex env u f then ev_t ex env u a else ev_t ex env u b
  | Sel (d, i) -> ev_d ex env u d (ev_t ex env u i)

and ev_d ex env u d =
  match d with
  | DCur x -> fun k -> get (mem_at ex u) x k
  | DAt (s, x) -> let w = state_of ex env s in fun k -> get (mem_at ex w) x k
  | DUpd (d', i, v) ->
      let i = ev_t ex env u i and v = ev_t ex env u v and f = ev_d ex env u d' in
      fun k -> if k = i then v else f k

and ev_f ex env u f =
  let range = List.init ((2 * !qbound) + 1) (fun i -> i - !qbound) in
  match f with
  | Cmp (Le, a, b) -> ev_t ex env u a <= ev_t ex env u b
  | Cmp (Lt, a, b) -> ev_t ex env u a < ev_t ex env u b
  | Cmp (Eq, a, b) -> ev_t ex env u a = ev_t ex env u b
  | Tru -> true
  | Fls -> false
  | Not g -> not (ev_f ex env u g)
  | And (a, b) -> ev_f ex env u a && ev_f ex env u b
  | Or (a, b) -> ev_f ex env u a || ev_f ex env u b
  | Imp (a, b) -> (not (ev_f ex env u a)) || ev_f ex env u b
  | Iff (a, b) -> ev_f ex env u a = ev_f ex env u b
  | At (s, g) -> ev_f ex env (state_of ex env s) g
  | ExB (r, s, g) ->
      List.exists
        (fun w ->
          match st_suffix ~prefix:{ base = Eps; path = u } { base = Eps; path = w } with
          | Some _ -> in_rel ~n_at:(n_frame ex.prog ex.tar) u w r && ev_f ex { env with e_sv = (s, w) :: env.e_sv } u g
          | None -> false)
        ex.states
  | AllB (r, s, g) -> not (ev_f ex env u (ExB (r, s, Not g)))
  | Dia (r, g) -> ev_f ex env u (ExB (r, "_dia", At (sv "_dia", g)))
  | Box (r, g) -> not (ev_f ex env u (Dia (r, Not g)))
  | ExI (k, g) -> List.exists (fun n -> ev_f ex { env with e_lv = (k, n) :: env.e_lv } u g) range
  | AllI (k, g) -> List.for_all (fun n -> ev_f ex { env with e_lv = (k, n) :: env.e_lv } u g) range
  | Perm (a, b, l, h) ->
      (* Lemma C.2 of [1]: Perm iff a bijection of [l, h) exists, i.e. iff the multisets agree *)
      let arr = ev_d ex env u in
      let l = ev_t ex env u l and h = ev_t ex env u h in
      if h <= l then true
      else
        let sorted d = List.sort compare (List.init (h - l) (fun i -> arr d (l + i))) in
        sorted a = sorted b
  | Nom s -> state_of ex env s = u
  | Pred (r, _) -> failwith ("exec: the relation " ^ r ^ " is uninterpreted")
  | Meta (n, _, _) -> failwith ("exec: metavariable " ^ n)

(** Check phi at every state of the execution; returns the violating states. *)
let violations ex phi =
  List.filter (fun u -> not (ev_f ex { e_lv = []; e_sv = [] } u phi)) ex.states
