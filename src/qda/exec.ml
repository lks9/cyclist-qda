(* Executions of Repeat_arr programs (Def. 2.4, Table 1 of Graetz 2027), for
   cyclist qda run: it runs a program on a concrete input. It is
   independent of the calculus.

   References are those of doc/qda/README.md. *)

open Ast
open Program
module IM = Map.Make (Int)
module SM = Map.Make (String)

type word = letter list

type mem = { arrays : int IM.t SM.t; default : string -> int -> int }
(** Memory: variable -> (index -> value), with a default for unset entries. *)

let get m x k =
  match SM.find_opt x m.arrays with
  | Some a -> (
      match IM.find_opt k a with Some v -> v | None -> m.default x k)
  | None -> m.default x k

let set m x k v =
  let a = match SM.find_opt x m.arrays with Some a -> a | None -> IM.empty in
  { m with arrays = SM.add x (IM.add k v a) m.arrays }

(** Copy the whole array [y] of [src] to variable [x] of [dst]. *)
let copy_array ~dst x ~src y =
  let a =
    match SM.find_opt y src.arrays with Some a -> a | None -> IM.empty
  in
  let d = src.default in
  {
    arrays = SM.add x a dst.arrays;
    default = (fun z k -> if z = x then d y k else dst.default z k);
  }

type execution = {
  states : word list;  (** the trace, in order *)
  tar : (word, int) Hashtbl.t;
  vals : (word, mem) Hashtbl.t;
  terminated : bool;
  prog : program;
}

(* expressions of programs *)
let string_of_word w =
  if w = [] then "eps" else String.concat "." (List.map string_of_letter w)

(* The integers of the calculus are unbounded, those of OCaml have 63
   bits: an operation whose value is outside them raises [Overflow_op],
   and the run ends with [Overflow] at the state of the statement, instead
   of going on with a value that no execution of the semantics has. *)
exception Overflow_op
exception Overflow of word

let add a b =
  let s = a + b in
  if a >= 0 = (b >= 0) && s >= 0 <> (a >= 0) then raise Overflow_op else s

let sub a b =
  let s = a - b in
  if a >= 0 <> (b >= 0) && s >= 0 <> (a >= 0) then raise Overflow_op else s

let mul a b =
  if a = 0 || b = 0 then 0
  else if (a = -1 && b = min_int) || (b = -1 && a = min_int) then
    raise Overflow_op
  else
    let p = a * b in
    if p / b <> a then raise Overflow_op else p

let neg a = if a = min_int then raise Overflow_op else -a

(* expressions of programs *)

let rec eval_e m = function
  | Num n -> n
  | Var (x, i) -> get m x (eval_e m i)
  | Add (a, b) -> add (eval_e m a) (eval_e m b)
  | Sub (a, b) -> sub (eval_e m a) (eval_e m b)
  | Mul (a, b) -> mul (eval_e m a) (eval_e m b)
  | Div (a, b) ->
      let y = eval_e m b in
      if y = 0 then 0
      else
        let x = eval_e m a in
        if x = min_int && y = -1 then raise Overflow_op else ediv x y
  | Mod (a, b) ->
      let y = eval_e m b in
      if y = 0 then 0
      else if y = min_int then raise Overflow_op
      else emod (eval_e m a) y
  | Abs a ->
      let x = eval_e m a in
      if x = min_int then raise Overflow_op else abs x
  | Neg a -> neg (eval_e m a)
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
  | x :: r -> (
      match split_last r with Some (p, l) -> Some (x :: p, l) | None -> None)

(** The next state s.i+ after line i of a frame s of f (Def. 2.3 of Graetz
    2027). *)
let next_idx f s i =
  match (stmt_at f i, stmt_at f (i + 1)) with
  | Some End, _ -> s @ [ Hash ]
  | _, Some Repeat -> s @ [ Dollar ]
  | _ -> s @ [ L (i + 1) ]

(** Run the program from the input (the procedure tar0 of the frame eps, nu_eps,
    seeds) for at most [max_steps] steps (Table 1 of Graetz 2027, with the main
    statement call tar0(), whose frame eps has the memory nu_eps). The state 0
    starts with its seed, not with the memory of eps. The repeat in s.$ enters
    s.$.0 with the same values, and s.$.# gives s.#. *)
let run ?(max_steps = 100000) (prog : program) ~(tar0 : int) ~(nu_eps : mem)
    ~(seed : word -> string -> int -> int) =
  let tar = Hashtbl.create 64 and vals = Hashtbl.create 1024 in
  let fresh w = { arrays = SM.empty; default = seed w } in
  Hashtbl.replace tar [] tar0;
  Hashtbl.replace vals [] nu_eps;
  let trace = ref [ [] ] in
  let rec loop w steps =
    if steps >= max_steps then false
    else
      let v = Hashtbl.find vals w in
      let next w' m =
        Hashtbl.replace vals w' m;
        trace := w' :: !trace;
        loop w' (steps + 1)
      in
      match split_last w with
      | None -> next [ L 0 ] (fresh [ L 0 ])
      | Some ([], Hash) -> true
      | Some (s, Hash) -> (
          (* the return state of the frame s = s'.j: return to s'.j+ (Table 1) *)
          match split_last s with
          | Some (s', Dollar) -> next (s' @ [ Hash ]) v
          | Some (s', L j) -> (
              let caller = Hashtbl.find vals s in
              let f = find_proc prog (Hashtbl.find tar s') in
              match stmt_at f j with
              | Some (Call (_, args)) ->
                  let hp = find_proc prog (Hashtbl.find tar s) in
                  let m = ref caller in
                  let rec back ps as_ =
                    match (ps, as_) with
                    | p :: ps, ByRef y :: as_ ->
                        m := copy_array ~dst:!m y ~src:v p;
                        back ps as_
                    | _ :: ps, _ :: as_ -> back ps as_
                    | _ -> ()
                  in
                  back hp.params args;
                  next (next_idx f s' j) !m
              | _ -> failwith "return from a non-call")
          | Some (_, Hash) | None -> failwith "ill-formed state")
      | Some (s, L _) when not (declared prog (Hashtbl.find tar s)) ->
          (* an extern procedure runs one step here, which gives its
             parameters arbitrary values (the seeds of its return state) *)
          let r = s @ [ Hash ] in
          let ps = (find_proc prog (Hashtbl.find tar s)).params in
          let arrays = SM.filter (fun x _ -> not (List.mem x ps)) v.arrays in
          next r
            {
              arrays;
              default =
                (fun x k -> if List.mem x ps then seed r x k else v.default x k);
            }
      | Some (s, L i) -> (
          let f = find_proc prog (Hashtbl.find tar s) in
          match stmt_at f i with
          | None -> failwith ("no line " ^ string_of_int i)
          | Some (Call (h, args)) ->
              Hashtbl.replace tar w h;
              let hp = find_proc prog h in
              let m = ref (fresh (w @ [ L 0 ])) in
              List.iter2
                (fun p a -> m := copy_array ~dst:!m p ~src:v (arg_var a))
                hp.params args;
              next (w @ [ L 0 ]) !m
          | Some Repeat -> failwith "ill-formed state"
          | Some (Assign (x, e1, e2)) ->
              let k, value =
                try (eval_e v e1, eval_e v e2)
                with Overflow_op -> raise (Overflow w)
              in
              next (next_idx f s i) (set v x k value)
          | Some End -> next (s @ [ Hash ]) v
          | Some (IfRet c) ->
              let b = try eval_c v c with Overflow_op -> raise (Overflow w) in
              if b then next (s @ [ Hash ]) v else next (next_idx f s i) v)
      | Some (s, Dollar) ->
          (* the repeat: the next iteration, with the same values *)
          Hashtbl.replace tar w (Hashtbl.find tar s);
          next (w @ [ L 0 ]) v
  in
  let terminated = loop [] 0 in
  { states = List.rev !trace; tar; vals; terminated; prog }

(* tar(w), and a junk value -1 if w is not a frame *)
let tar_of ex w = try Hashtbl.find ex.tar w with Not_found -> -1

let mem_at ex w =
  try Hashtbl.find ex.vals w
  with Not_found -> { arrays = SM.empty; default = (fun _ _ -> 0) }
