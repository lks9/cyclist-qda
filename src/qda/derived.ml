(* The derived rules of the calculus: the rules for /\, \/, ! and <->
   (Sect. 3 of Graetz 2027), the modal and binder rules of Fig. 6 and their
   specializations to words, exists-alpha-R and prefix with a derivable
   membership, the membership axioms and the lemma rule (see
   doc/qda/calculus.md).

   This module is not trusted. Each derived rule is a schema of [Kernel]:
   the functions below build, once for each shape of the rule, its
   conclusion, premises and a derivation from primitive rules applied to
   schematic sequents; [Kernel.make_schema] checks the derivation, and
   every application of the rule is an instance made by [Kernel.apply]. A
   wrong derivation here is rejected by the kernel; it cannot make an
   unsound application.

   The module includes [Kernel]: the provers use [Derived] for every rule,
   primitive or derived. Where a rule has a primitive and a derived case
   (binder_l, witness_r, term_witness, prefix), the function here handles
   the derived cases and passes the others to [Kernel].

   References are those of doc/qda/README.md. *)

open Generic
open Ast
open Program
include Kernel

(* ------------------------------------------------------------------------- *)
(* Derivations of schemas                                                    *)
(* ------------------------------------------------------------------------- *)

type tac = Seq.t -> pf
(** A tactic derives a sequent (as a derivation of a schema). *)

let prems_of (a : app) = List.map (fun (p, _, _) -> p) a.prems

let by1 a (k : tac) =
  match prems_of a with
  | [ p ] -> PRule (a, [ k p ])
  | _ -> fail "%s: one premise expected" a.name

let by2 a (k1 : tac) (k2 : tac) =
  match prems_of a with
  | [ p; q ] -> PRule (a, [ k1 p; k2 q ])
  | _ -> fail "%s: two premises expected" a.name

let ax a =
  if a.prems = [] then PRule (a, []) else fail "%s: not an axiom" a.name

(** Weaken to [p], then [k]. *)
let wk_to (p : Seq.t) (k : tac) : tac =
 fun s -> if Seq.equal s p then k s else PRule (Kernel.wk s p, [ k p ])

let prem i p : tac = wk_to p (fun _ -> POpen i)
let leaf p : tac = wk_to p (fun _ -> PLeaf)
let close : tac = fun s -> ax (Kernel.id s)
let unf f (k : tac) : tac = fun s -> by1 (unfold s f) k
let impl f k1 k2 : tac = fun s -> by2 (imp_l s f) k1 k2
let impr f k : tac = fun s -> by1 (imp_r s f) k
let cut_ f k1 k2 : tac = fun s -> by2 (Kernel.cut s f) k1 k2

(** The definition of an abbreviation, as [unfold] adds it. *)
let defn = function
  | Lab (t, g) -> (
      match definition g with
      | Some d -> lab t d
      | None -> fail "defn: not an abbreviation")
  | Mem _ -> fail "defn: membership atom"

let schemas : (string, schema) Hashtbl.t = Hashtbl.create 64

(** The key of a word in the key of a schema: with the parentheses of the
    sequences, since the schema of [a.(b.c)] is not one of [(a.b).c]
    (string_of_rel prints both as a.b.c) *)
let rec word_key = function
  | RSeq (a, b) -> "(" ^ word_key a ^ "." ^ word_key b ^ ")"
  | RAlt (a, b) -> "(" ^ word_key a ^ "|" ^ word_key b ^ ")"
  | RStar a -> word_key a ^ "*"
  | r -> string_of_rel r

(** The schema [key], made by [build] on first use. *)
let schema key (build : unit -> string * Seq.t * Seq.t list * tac) =
  match Hashtbl.find_opt schemas key with
  | Some sc -> sc
  | None ->
      let sc =
        try
          let name, conc, prems, t = build () in
          make_schema name ~conc ~prems (t conc)
        with Inapplicable msg ->
          (* a derivation of a schema failed: a bug of this module *)
          Warn.report "derived rule %s: no schema: %s" key msg;
          raise (Inapplicable msg)
      in
      Hashtbl.replace schemas key sc;
      sc

let mk = Seq.mk

(* schema variables *)
let t_ = sv "?t"
let x_ = sv "?x"
let r_ = sv "?r"
let rr = RMeta "?R"
let p0 = Meta ("?P", [], [])
let q0 = Meta ("?Q", [], [])

(** ?P applied to the state bound at depth 0 ([sigma] is its name in the normal
    form) and to a state term. *)
let pst x = Meta ("?P", [ x ], [])

let plv t = Meta ("?P", [], [ t ])
let b0 = "_b0"
let inst_st l = { no_inst with i_st = l }

(* ------------------------------------------------------------------------- *)
(* Membership axioms (in-eps, in-a-R, in-.-R, in-u-R, in-*-R, in-any-R)      *)
(* ------------------------------------------------------------------------- *)

(** The word of a relation without choice, star or wildcard. *)
let rec word_of = function
  | REps -> Some []
  | RLet a -> Some [ a ]
  | RSeq (a, b) -> (
      match (word_of a, word_of b) with
      | Some x, Some y -> Some (x @ y)
      | _ -> None)
  | _ -> None

let st_word tau w = st_append tau w

(** How tau' in tau.alpha is derived by the right membership rules, from atoms
    of the antecedent ([MAx]). *)
type member_match =
  | MAx
  | MEps  (** in-eps *)
  | MLet of member_match
  | MAny of letter * member_match
  | MSeq of st * member_match * member_match
  | MAlt of bool * member_match
  | MStar0
  | MStar1 of st * member_match * member_match

let splits v =
  List.init
    (List.length v + 1)
    (fun k ->
      (List.filteri (fun i _ -> i < k) v, List.filteri (fun i _ -> i >= k) v))

(** tau.v in tau.alpha for v in L(alpha). *)
let rec match_word t v r =
  let in_l _ v r = in_rel [] v r in
  match r with
  | REps -> if v = [] then Some MEps else None
  | RLet a -> if v = [ a ] then Some (MLet MEps) else None
  | RAny -> ( match v with [ a ] -> Some (MAny (a, MLet MEps)) | _ -> None)
  | RInner -> (
      match v with [ L i ] -> Some (MAny (L i, MLet MEps)) | _ -> None)
  | RSeq (a, b) ->
      List.find_map
        (fun (v1, v2) ->
          if in_l t v1 a && in_l (st_word t v1) v2 b then
            match (match_word t v1 a, match_word (st_word t v1) v2 b) with
            | Some p1, Some p2 -> Some (MSeq (st_word t v1, p1, p2))
            | _ -> None
          else None)
        (splits v)
  | RAlt (a, b) -> (
      match match_word t v a with
      | Some p -> Some (MAlt (true, p))
      | None -> Option.map (fun p -> MAlt (false, p)) (match_word t v b))
  | RStar a ->
      if v = [] then Some MStar0
      else
        List.find_map
          (fun (v1, v2) ->
            if v1 <> [] && in_l t v1 a && in_l (st_word t v1) v2 r then
              match (match_word t v1 a, match_word (st_word t v1) v2 r) with
              | Some p1, Some p2 -> Some (MStar1 (st_word t v1, p1, p2))
              | _ -> None
            else None)
          (splits v)
  | REmpty | RMeta _ -> None

type auto = { rel : rel; i : int; o : int; sub : auto list }
(** A match of tau' in tau.alpha (tau' a member of it) from the membership atoms
    [atoms], and the atoms it uses: a path in the product of the states with the
    automaton of alpha. The automaton has an entry and an exit for every
    subexpression; a step reads a letter (x to x.a, only toward tau' or the
    source of an atom: the states are known there) or passes a subexpression
    beta by an atom mu in x.beta (x at its entry, mu at its exit: the word
    between them is not known). tau' is a member if (tau', exit of alpha) is
    reachable from (tau, entry of alpha); the path, read along alpha, is the
    match. *)

type step = Eps | Read of letter | Atom of sf

let match_member atoms t' t r =
  (* the automaton: an edge from an entry or exit (Eps), a letter
     (Read), or by an atom (Atom: the subexpression it passes) *)
  let edges = Hashtbl.create 32 and n = ref 0 in
  let edge a k = Hashtbl.add edges a k in
  let rec build r =
    let i = !n and o = !n + 1 in
    n := !n + 2;
    let sub =
      match r with
      | RSeq (a, b) | RAlt (a, b) -> [ build a; build b ]
      | RStar a -> [ build a ]
      | _ -> []
    in
    edge i (`Pass (r, o));
    (match (r, sub) with
    | REps, _ -> edge i (`Eps o)
    | (RLet _ | RAny | RInner), _ -> edge i (`Letter (r, o))
    | RSeq _, [ a; b ] ->
        edge i (`Eps a.i);
        edge a.o (`Eps b.i);
        edge b.o (`Eps o)
    | RAlt _, [ a; b ] ->
        edge i (`Eps a.i);
        edge i (`Eps b.i);
        edge a.o (`Eps o);
        edge b.o (`Eps o)
    | RStar _, [ a ] ->
        edge i (`Eps o);
        edge i (`Eps a.i);
        edge a.o (`Eps i)
    | _ -> ());
    { rel = r; i; o; sub }
  in
  let au = build r in
  (* the letters read at x: toward tau' and the sources of atoms *)
  let known =
    t'
    :: List.filter_map (function Mem (_, x0, _) -> Some x0 | _ -> None) atoms
  in
  let letters x =
    List.sort_uniq compare
      (List.filter_map
         (fun y ->
           match st_suffix ~prefix:x y with
           | Some (l :: _) -> Some l
           | _ -> None)
         known)
  in
  (* breadth first, with the step into each node *)
  let from = Hashtbl.create 64 and queue = Queue.create () in
  let visit node prev =
    if not (Hashtbl.mem from node) then (
      Hashtbl.add from node prev;
      Queue.add node queue)
  in
  visit (t, au.i) None;
  while not (Queue.is_empty queue || Hashtbl.mem from (t', au.o)) do
    let ((x, q) as node) = Queue.pop queue in
    (* a step of the search for a match: of the budget *)
    Smt.step ();
    List.iter
      (function
        | `Eps q' -> visit (x, q') (Some (node, Eps))
        | `Letter (rl, q') ->
            List.iter
              (fun l ->
                if match_word x [ l ] rl <> None then
                  visit (x +/ l, q') (Some (node, Read l)))
              (letters x)
        | `Pass (rl, q') ->
            List.iter
              (function
                | Mem (mu, x0, b) as f when x0 = x && b = rl ->
                    visit (mu, q') (Some (node, Atom f))
                | _ -> ())
              atoms)
      (Hashtbl.find_all edges q)
  done;
  if not (Hashtbl.mem from (t', au.o)) then None
  else
    (* the path, and the match read from it along alpha *)
    let rec path node acc =
      match Hashtbl.find from node with
      | None -> acc
      | Some (prev, st) -> path prev ((st, snd node) :: acc)
    in
    let steps = ref (path (t', au.o) []) and x = ref t and used = ref [] in
    let next () =
      match !steps with
      | s :: rest ->
          steps := rest;
          s
      | [] -> fail "member match: path"
    in
    let rec read a =
      match !steps with
      | (Atom (Mem (mu, _, _) as f), q) :: rest when q = a.o ->
          steps := rest;
          x := mu;
          used := f :: !used;
          MAx
      | _ -> (
          match (a.rel, a.sub) with
          | REps, _ ->
              ignore (next ());
              MEps
          | (RLet _ | RAny | RInner), _ -> (
              match next () with
              | Read l, _ ->
                  let m = match_word !x [ l ] a.rel in
                  x := !x +/ l;
                  Option.get m
              | _ -> fail "member match: letter")
          | RSeq _, [ b; c ] ->
              ignore (next ());
              let pb = read b in
              let mid = !x in
              ignore (next ());
              let pc = read c in
              ignore (next ());
              MSeq (mid, pb, pc)
          | RAlt _, [ b; c ] ->
              let left = snd (next ()) = b.i in
              let p = read (if left then b else c) in
              ignore (next ());
              MAlt (left, p)
          | RStar _, [ b ] ->
              if snd (next ()) = a.o then MStar0
              else
                let p1 = read b in
                let mid = !x in
                ignore (next ());
                let p2 = read a in
                MStar1 (mid, p1, p2)
          | _ -> fail "member match")
    in
    let m = read au in
    Some (m, List.rev !used)

(** The derivation of U => tau' in tau.alpha by a match. *)
let rec build_member u t' t r m : tac =
 fun s ->
  let g = Mem (t', t, r) in
  let goal r' = mk u [ Mem (t', t, r') ] in
  match (m, r) with
  | MAx, _ -> close s
  | MEps, _ -> ax (mem_r s g)
  | MLet p, RLet a -> by1 (mem_r s g) (build_member u t' (t +/ a) REps p)
  | MAny (a, p), RAny ->
      by1 (mem_r ~letter:a s g) (build_member u t' t (RLet a) p)
  | MAny ((L i as a), p), RInner ->
      by1 (mem_inner_r s g i) (build_member u t' t (RLet a) p)
  | MSeq (mu, p1, p2), RSeq (a, b) ->
      by2 (mem_r ~mu s g) (build_member u mu t a p1) (build_member u t' mu b p2)
  | MAlt (left, p), RAlt (a, b) ->
      let r' = if left then a else b in
      by1 (mem_r s g) (wk_to (goal r') (build_member u t' t r' p))
  | MStar0, RStar _ ->
      by1 (mem_r s g)
        (wk_to (goal REps) (fun s -> ax (mem_r s (Mem (t', t, REps)))))
  | MStar1 (mu, p1, p2), RStar a ->
      let r' = RSeq (a, r) in
      by1 (mem_r s g)
        (wk_to (goal r') (build_member u t' t r' (MSeq (mu, p1, p2))))
  | _ -> fail "member match"

(* The state variables of membership atoms, renamed to schema variables
   (the schema of a membership axiom is shared by all sequents that differ
   only in the names of state variables). *)
let abstract_bases (fs : sf list) =
  let bases =
    List.sort_uniq compare (List.concat_map (fun f -> fst (fv_sf f)) fs)
  in
  let ren = List.mapi (fun i v -> (v, "?s" ^ string_of_int i)) bases in
  let abs_sf f =
    subst_sf ~st:(List.map (fun (v, a) -> (v, sv a)) ren) ~lv:[] f
  in
  (abs_sf, List.map (fun (v, a) -> (a, sv v)) ren)

(** A membership atom of the succedent derivable from atoms of the antecedent:
    the match, the atom and the atoms used. *)
let derivable_member (s : Seq.t) =
  let atoms =
    FS.elements (FS.filter (function Mem _ -> true | _ -> false) s.ante)
  in
  FS.fold
    (fun f acc ->
      match (acc, f) with
      | Some _, _ -> acc
      | None, Mem (t', t, r) ->
          Option.map
            (fun (p, u) -> (f, p, List.sort_uniq compare u))
            (match_member atoms t' t r)
      | None, _ -> None)
    s.succ None

(** The membership axioms: an atom of the succedent is derivable by the right
    membership rules from atoms of the antecedent; or in-empty-L. *)
let mem_ax (s : Seq.t) =
  match derivable_member s with
  | Some (g, _, used) ->
      let abs, back = abstract_bases (g :: used) in
      let g' = abs g and used' = List.map abs used in
      let conc = mk used' [ g' ] in
      let sc =
        schema
          (* the relations with all parentheses: 1.(2.1) and (1.2).1 are
             printed alike *)
          ("mem " ^ Seq.to_string conc
          ^ String.concat " "
              (List.filter_map
                 (function Mem (_, _, r) -> Some (word_key r) | _ -> None)
                 (g' :: used')))
          (fun () ->
            match (g', derivable_member conc) with
            | Mem (t', t, r), Some (Mem (t1, t2, r2), m, _)
              when t1 = t' && t2 = t && r2 = r ->
                ( "in-eps, in-a-R, in-.-R, in-u-R, in-*-R, in-any-R, in-inner-R",
                  conc,
                  [],
                  build_member used' t' t r m )
            | _ -> fail "membership schema")
      in
      apply sc (inst_st back) s []
  | None -> Kernel.mem_empty_l s

(* ------------------------------------------------------------------------- *)
(* Propositional rules (abbreviations, Sect. 3 of Graetz 2027)              *)
(* ------------------------------------------------------------------------- *)

(* @t (a /\ b) in the antecedent, then [k] with @t a, @t b *)
let andl t a b (k : tac) : tac =
  let f = lab t (And (a, b)) in
  let d1 = defn f in
  let i1 = lab t (Imp (a, Not b)) and n2 = lab t (Not b) in
  unf f (unf d1 (impl (defn d1) (impr i1 (unf n2 (impr (defn n2) k))) close))

(* @t (a /\ b) in the succedent: [k0] with @t a, [k1] with @t b *)
let andr t a b (k0 : tac) (k1 : tac) : tac =
  let f = lab t (And (a, b)) in
  let d1 = defn f in
  let i1 = lab t (Imp (a, Not b)) and n2 = lab t (Not b) in
  unf f
    (unf d1 (impr (defn d1) (impl i1 k0 (unf n2 (impl (defn n2) k1 close)))))

let prop_schema name =
  schema name (fun () ->
      let l g = lab t_ g in
      let pq = Imp (p0, q0) and qp = Imp (q0, p0) in
      match name with
      | "/\\L" ->
          let p = mk [ l p0; l q0 ] [] in
          (name, mk [ l (And (p0, q0)) ] [], [ p ], andl t_ p0 q0 (prem 0 p))
      | "\\/L" ->
          let f = l (Or (p0, q0)) and n = l (Not p0) in
          let pa = mk [ l p0 ] [] and pb = mk [ l q0 ] [] in
          ( name,
            mk [ f ] [],
            [ pa; pb ],
            unf f
              (impl (defn f) (unf n (impr (defn n) (prem 0 pa))) (prem 1 pb)) )
      | "!L" ->
          let f = l (Not p0) in
          let p = mk [] [ l p0 ] in
          (name, mk [ f ] [], [ p ], unf f (impl (defn f) (prem 0 p) close))
      | "<->L" ->
          let f = l (Iff (p0, q0)) in
          let p = mk [ l pq; l qp ] [] in
          (name, mk [ f ] [], [ p ], unf f (andl t_ pq qp (prem 0 p)))
      | "/\\R" ->
          let pa = mk [] [ l p0 ] and pb = mk [] [ l q0 ] in
          ( name,
            mk [] [ l (And (p0, q0)) ],
            [ pa; pb ],
            andr t_ p0 q0 (prem 0 pa) (prem 1 pb) )
      | "\\/R" ->
          let f = l (Or (p0, q0)) and n = l (Not p0) in
          let p = mk [] [ l p0; l q0 ] in
          ( name,
            mk [] [ f ],
            [ p ],
            unf f (impr (defn f) (unf n (impl (defn n) (prem 0 p) close))) )
      | "!R" ->
          let f = l (Not p0) in
          let p = mk [ l p0 ] [] in
          (name, mk [] [ f ], [ p ], unf f (impr (defn f) (prem 0 p)))
      | "<->R" ->
          let f = l (Iff (p0, q0)) in
          let pa = mk [] [ l pq ] and pb = mk [] [ l qp ] in
          ( name,
            mk [] [ f ],
            [ pa; pb ],
            unf f (andr t_ pq qp (prem 0 pa) (prem 1 pb)) )
      (* one part is known: there is one case *)
      | "\\/L1" ->
          let f = l (Or (p0, q0)) and n = l (Not p0) in
          ( name,
            mk [ f ] [ l p0 ],
            [ mk [ l q0 ] [ l p0 ] ],
            unf f
              (impl (defn f)
                 (unf n (impr (defn n) close))
                 (prem 0 (mk [ l q0 ] [ l p0 ]))) )
      | "\\/L2" ->
          let f = l (Or (p0, q0)) and n = l (Not p0) in
          ( name,
            mk [ f ] [ l q0 ],
            [ mk [ l p0 ] [ l q0 ] ],
            unf f
              (impl (defn f)
                 (unf n (impr (defn n) (prem 0 (mk [ l p0 ] [ l q0 ]))))
                 close) )
      | "->L1" ->
          ( name,
            mk [ l pq; l p0 ] [],
            [ mk [ l q0; l p0 ] [] ],
            impl (l pq) close (prem 0 (mk [ l q0; l p0 ] [])) )
      | "->L2" ->
          ( name,
            mk [ l pq ] [ l q0 ],
            [ mk [] [ l p0; l q0 ] ],
            impl (l pq) (prem 0 (mk [] [ l p0; l q0 ])) close )
      | "/\\R1" ->
          ( name,
            mk [ l p0 ] [ l (And (p0, q0)) ],
            [ mk [ l p0 ] [ l q0 ] ],
            andr t_ p0 q0 close (prem 0 (mk [ l p0 ] [ l q0 ])) )
      | "/\\R2" ->
          ( name,
            mk [ l q0 ] [ l (And (p0, q0)) ],
            [ mk [ l q0 ] [ l p0 ] ],
            andr t_ p0 q0 (prem 0 (mk [ l q0 ] [ l p0 ])) close )
      | _ -> fail "no propositional rule %s" name)

let inst_pq tau a b =
  {
    no_inst with
    i_st = [ ("?t", tau) ];
    i_fm = [ ("?P", ([], [], a)); ("?Q", ([], [], b)) ];
  }

(** The derived rules for /\, \/, ! and <-> (abbreviations, Sect. 3 of Graetz
    2027). *)
let prop_l (s : Seq.t) f =
  require_ante s f "propositional L";
  match f with
  | Lab (tau, And (a, b)) -> apply (prop_schema "/\\L") (inst_pq tau a b) s []
  | Lab (tau, Or (a, b)) -> apply (prop_schema "\\/L") (inst_pq tau a b) s []
  | Lab (tau, Not a) -> apply (prop_schema "!L") (inst_pq tau a Tru) s []
  | Lab (tau, Iff (a, b)) -> apply (prop_schema "<->L") (inst_pq tau a b) s []
  | _ -> fail "propositional L"

let prop_r (s : Seq.t) f =
  require_succ s f "propositional R";
  match f with
  | Lab (tau, And (a, b)) -> apply (prop_schema "/\\R") (inst_pq tau a b) s []
  | Lab (tau, Or (a, b)) -> apply (prop_schema "\\/R") (inst_pq tau a b) s []
  | Lab (tau, Not a) -> apply (prop_schema "!R") (inst_pq tau a Tru) s []
  | Lab (tau, Iff (a, b)) -> apply (prop_schema "<->R") (inst_pq tau a b) s []
  | _ -> fail "propositional R"

(** The rules for \/ and -> on the left and /\ on the right with one premise, if
    a part is known: A on the left is true, A on the right is false. With what
    is left of f; nothing, if f is dropped, as it says nothing new. *)
let known (s : Seq.t) side f =
  let yes g = Seq.FS.mem g s.ante and no g = Seq.FS.mem g s.succ in
  let use name a b rest =
    Some
      ( apply (prop_schema name)
          (inst_pq (match f with Lab (t, _) -> t | _ -> eps) a b)
          s [],
        Some rest )
  in
  let drop () = Some (Kernel.wk s (Seq.rem_ante f s), None) in
  match (f, side) with
  | Lab (t, Or (a, b)), `L ->
      let a' = lab t a and b' = lab t b in
      if yes a' || yes b' then drop ()
      else if no a' then use "\\/L1" a b (`L, b')
      else if no b' then use "\\/L2" a b (`L, a')
      else None
  | Lab (t, Imp (a, b)), `L ->
      let a' = lab t a and b' = lab t b in
      if no a' || yes b' then drop ()
      else if yes a' then use "->L1" a b (`L, b')
      else if no b' then use "->L2" a b (`R, a')
      else None
  | Lab (t, And (a, b)), `R ->
      let a' = lab t a and b' = lab t b in
      if yes a' then use "/\\R1" a b (`R, b')
      else if yes b' then use "/\\R2" a b (`R, a')
      else None
  | _ -> None

(* ------------------------------------------------------------------------- *)
(* Modal and binder rules (Fig. 6 of Graetz 2027), specialized to words     *)
(* ------------------------------------------------------------------------- *)

(* Q(x), x in t.r in the antecedent for a word r: replace x by t.w (in-.-L,
   in-a-L, in-eps-L), then [k] *)
let elim_word x t r (k : tac) : tac =
  let n = ref 0 in
  let rec go x t r (k : tac) : tac =
   fun s ->
    match r with
    | REps -> by1 (rep s (Mem (x, t, REps))) k
    | RLet a -> by1 (mem_l s (Mem (x, t, RLet a))) (go x (t +/ a) REps k)
    | RSeq (a, b) ->
        let mu = "?m" ^ string_of_int !n in
        incr n;
        let w1 =
          match word_of a with Some w -> w | None -> fail "not a word"
        in
        by1
          (mem_l ~fresh:mu s (Mem (x, t, r)))
          (fun s -> by1 (q_var s mu) (go (sv mu) t a (go x (st_word t w1) b k)))
    | _ -> fail "not a word"
  in
  go x t r k

(* the schemas of the left rules for <alpha> and exists<alpha> (eigenvariable
   ?r) and their specializations to a word r *)
let binder_l_schema kind r =
  let word = word_of r in
  let key = kind ^ match word with Some _ -> " " ^ word_key r | None -> "" in
  schema key (fun () ->
      let r' = match word with Some _ -> r | None -> rr in
      let fin x = match word with Some w -> st_word t_ w | None -> x in
      let after k =
        match word with Some _ -> elim_word r_ t_ r k | None -> k
      in
      let atoms =
        match word with Some _ -> [] | None -> [ mkQ r_; Mem (r_, t_, rr) ]
      in
      match kind with
      | "<alpha>L" ->
          let f = lab t_ (Dia (r', p0)) in
          let d = defn f in
          let p = mk ([ mkQ (fin r_); lab (fin r_) p0 ] @ atoms) [] in
          ( (match word with Some _ -> "<a>L" | None -> "<alpha>L"),
            mk [ f ] [],
            [ p ],
            unf f (fun s ->
                by1 (Kernel.binder_l ~fresh:"?r" s d) (fun s ->
                    by1 (q_var s "?r") (after (prem 0 p)))) )
      | _ ->
          let f = lab t_ (ExB (r', b0, pst (sv b0))) in
          let p = mk ([ mkQ (fin r_); lab t_ (pst (fin r_)) ] @ atoms) [] in
          ( (match word with
            | Some _ -> "exists-alpha-L (word)"
            | None -> "exists-alpha-L"),
            mk [ f ] [],
            [ p ],
            fun s ->
              by1 (Kernel.binder_l ~fresh:"?r" s f) (fun s ->
                  by1 (q_var s "?r") (after (prem 0 p))) ))

(** <alpha>L, and exists-alpha-L and <a>L for a word w, where the state is tau.w
    itself; exists-alpha-L for other relations and exists-k-L are primitive. *)
let binder_l ?fresh (s : Seq.t) f =
  require_ante s f "binder L";
  let fresh_sv () =
    match fresh with
    | Some v when fresh_in s v && v <> "" -> v
    | _ -> fail "binder L: a fresh state variable is needed"
  in
  match f with
  | Lab (_, ExB (REps, _, Tru)) -> Kernel.binder_l ?fresh s f
  | Lab (tau, ExB (r, sg, phi)) when word_of r <> None ->
      apply
        (binder_l_schema "exists" r)
        {
          no_inst with
          i_st = [ ("?t", tau) ];
          i_fm = [ ("?P", ([ sg ], [], phi)) ];
        }
        s []
  | Lab (tau, ExB (r, sg, phi)) ->
      let rho = fresh_sv () in
      apply
        (binder_l_schema "exists" r)
        {
          no_inst with
          i_st = [ ("?t", tau); ("?r", sv rho) ];
          i_rl = [ ("?R", r) ];
          i_fm = [ ("?P", ([ sg ], [], phi)) ];
        }
        s []
  | Lab (tau, Dia (r, phi)) -> (
      match word_of r with
      | Some _ ->
          apply
            (binder_l_schema "<alpha>L" r)
            {
              no_inst with
              i_st = [ ("?t", tau) ];
              i_fm = [ ("?P", ([], [], phi)) ];
            }
            s []
      | None ->
          let rho = fresh_sv () in
          apply
            (binder_l_schema "<alpha>L" r)
            {
              no_inst with
              i_st = [ ("?t", tau); ("?r", sv rho) ];
              i_rl = [ ("?R", r) ];
              i_fm = [ ("?P", ([], [], phi)) ];
            }
            s [])
  | _ -> Kernel.binder_l ?fresh s f

(* the right rules with an eigenvariable: [alpha]R, forall-alpha-R,
   forall-k-R, and their specializations to a word r *)
let binder_r_schema kind r =
  let word = match kind with "forall-k-R" -> None | _ -> word_of r in
  let key = kind ^ match word with Some _ -> " " ^ word_key r | None -> "" in
  schema key (fun () ->
      let r' = match word with Some _ -> r | None -> rr in
      let fin x = match word with Some w -> st_word t_ w | None -> x in
      let after k =
        match word with Some _ -> elim_word r_ t_ r k | None -> k
      in
      let atoms =
        match word with Some _ -> [] | None -> [ Mem (r_, t_, rr) ]
      in
      match kind with
      | "[alpha]R" ->
          (* [r]P = !<r>!P *)
          let f = lab t_ (Box (r', p0)) in
          let d1 = defn f in
          let d2 = defn d1 in
          let dia = lab t_ (Dia (r', Not p0)) in
          let n = lab (fin r_) (Not p0) in
          let p = mk (mkQ (fin r_) :: atoms) [ lab (fin r_) p0 ] in
          ( (match word with Some _ -> "[a]R" | None -> "[alpha]R"),
            mk [] [ f ],
            [ p ],
            unf f
              (unf d1
                 (impr d2
                    (unf dia (fun s ->
                         by1
                           (Kernel.binder_l ~fresh:"?r" s (defn dia))
                           (fun s ->
                             by1 (q_var s "?r")
                               (after (unf n (impl (defn n) (prem 0 p) close))))))))
          )
      | "forall-alpha-R" ->
          (* forall[r] s. P(s) = !exists<r> s. !P(s) *)
          let f = lab t_ (AllB (r', b0, pst (sv b0))) in
          let d1 = defn f in
          let ex = lab t_ (ExB (r', b0, Not (pst (sv b0)))) in
          let n = lab t_ (Not (pst (fin r_))) in
          let p = mk (mkQ (fin r_) :: atoms) [ lab t_ (pst (fin r_)) ] in
          ( (match word with
            | Some _ -> "forall-alpha-R (word)"
            | None -> "forall-alpha-R"),
            mk [] [ f ],
            [ p ],
            unf f
              (unf d1
                 (impr (defn d1) (fun s ->
                      by1 (Kernel.binder_l ~fresh:"?r" s ex) (fun s ->
                          by1 (q_var s "?r")
                            (after (unf n (impl (defn n) (prem 0 p) close)))))))
          )
      | _ ->
          (* forall k. P(k) = !exists k. !P(k) *)
          let f = lab t_ (AllI (b0, plv (LV b0))) in
          let d1 = defn f in
          let ex = lab t_ (ExI (b0, Not (plv (LV b0)))) in
          let n = lab t_ (Not (plv (LV "?k"))) in
          let p = mk [] [ lab t_ (plv (LV "?k")) ] in
          ( "forall-k-R",
            mk [] [ f ],
            [ p ],
            unf f
              (unf d1
                 (impr (defn d1) (fun s ->
                      by1
                        (Kernel.binder_l ~fresh:"?k" s ex)
                        (unf n (impl (defn n) (prem 0 p) close))))) ))

(** Right rules with an eigenvariable: [alpha]R, forall-alpha-R, forall-k-R. *)
let binder_r ?fresh (s : Seq.t) f =
  require_succ s f "binder R";
  let fresh_sv () =
    match fresh with
    | Some v when fresh_in s v -> v
    | _ -> fail "binder R: a fresh state variable is needed"
  in
  let fm ps ks phi = [ ("?P", (ps, ks, phi)) ] in
  match f with
  | Lab (tau, Box (r, phi)) -> (
      match word_of r with
      | Some _ ->
          apply
            (binder_r_schema "[alpha]R" r)
            { no_inst with i_st = [ ("?t", tau) ]; i_fm = fm [] [] phi }
            s []
      | None ->
          let rho = fresh_sv () in
          apply
            (binder_r_schema "[alpha]R" r)
            {
              no_inst with
              i_st = [ ("?t", tau); ("?r", sv rho) ];
              i_rl = [ ("?R", r) ];
              i_fm = fm [] [] phi;
            }
            s [])
  | Lab (tau, AllB (r, sg, phi)) -> (
      match word_of r with
      | Some _ ->
          apply
            (binder_r_schema "forall-alpha-R" r)
            { no_inst with i_st = [ ("?t", tau) ]; i_fm = fm [ sg ] [] phi }
            s []
      | None ->
          let rho = fresh_sv () in
          apply
            (binder_r_schema "forall-alpha-R" r)
            {
              no_inst with
              i_st = [ ("?t", tau); ("?r", sv rho) ];
              i_rl = [ ("?R", r) ];
              i_fm = fm [ sg ] [] phi;
            }
            s [])
  | Lab (tau, AllI (k, phi)) when nonrigid f ->
      let k' =
        match fresh with
        | Some k' when fresh_lv_in s k' -> k'
        | _ -> fail "forall-k-R: fresh variable"
      in
      apply
        (binder_r_schema "forall-k-R" REps)
        {
          no_inst with
          i_st = [ ("?t", tau) ];
          i_lv = [ ("?k", LV k') ];
          i_fm = fm [] [ k ] phi;
        }
        s []
  | _ -> fail "binder R"

(* ------------------------------------------------------------------------- *)
(* Rules with a witness state or term                                        *)
(* ------------------------------------------------------------------------- *)

let witness_ok (s : Seq.t) t' tau r what =
  if not (Seq.hasQ s t') then
    fail "%s: Q(%s) not in the antecedent" what (string_of_st t');
  let atoms =
    FS.elements (FS.filter (function Mem _ -> true | _ -> false) s.ante)
  in
  if match_member atoms t' tau r = None then
    fail "%s: %s in %s.(%s) not derivable" what (string_of_st t')
      (string_of_st tau) (string_of_rel r)

(* the schemas with a witness ?x: [present] says that the membership
   ?x in ?t.?R is in the conclusion; otherwise it is introduced by a cut
   whose first premise is a leaf (closed by the membership axioms) *)
let witness_schema kind present =
  schema
    (kind ^ if present then "" else " (derivable)")
    (fun () ->
      let m = Mem (x_, t_, rr) in
      let side = mkQ x_ :: (if present then [ m ] else []) in
      let with_mem (body : tac) : tac =
        if present then body
        else fun s -> cut_ m (leaf (Seq.add_succ [ m ] s)) body s
      in
      match kind with
      | "<alpha>R" ->
          let f = lab t_ (Dia (rr, p0)) in
          let p = mk side [ lab x_ p0 ] in
          ( kind,
            mk side [ f ],
            [ p ],
            with_mem
              (unf f (fun s -> by1 (Kernel.witness_r s (defn f) x_) (prem 0 p)))
          )
      | "exists-alpha-R" ->
          let f = lab t_ (ExB (rr, b0, pst (sv b0))) in
          let p = mk side [ lab t_ (pst x_) ] in
          ( kind,
            mk side [ f ],
            [ p ],
            with_mem (fun s -> by1 (Kernel.witness_r s f x_) (prem 0 p)) )
      | "[alpha]L" ->
          (* [r]P = !<r>!P *)
          let f = lab t_ (Box (rr, p0)) in
          let d1 = defn f in
          let dia = lab t_ (Dia (rr, Not p0)) and n = lab x_ (Not p0) in
          let p = mk (f :: lab x_ p0 :: side) [] in
          ( kind,
            mk (f :: side) [],
            [ p ],
            with_mem
              (unf f
                 (unf d1
                    (impl (defn d1)
                       (unf dia (fun s ->
                            by1
                              (Kernel.witness_r s (defn dia) x_)
                              (unf n (impr (defn n) (prem 0 p)))))
                       close))) )
      | _ ->
          (* forall-alpha-L: forall[r] s. P(s) = !exists<r> s. !P(s) *)
          let f = lab t_ (AllB (rr, b0, pst (sv b0))) in
          let d1 = defn f in
          let ex = lab t_ (ExB (rr, b0, Not (pst (sv b0))))
          and n = lab t_ (Not (pst x_)) in
          let p = mk (f :: lab t_ (pst x_) :: side) [] in
          ( kind,
            mk (f :: side) [],
            [ p ],
            with_mem
              (unf f
                 (unf d1
                    (impl (defn d1)
                       (fun s ->
                         by1 (Kernel.witness_r s ex x_)
                           (unf n (impr (defn n) (prem 0 p))))
                       close))) ))

(* apply a witness schema; the leaf (if any) is closed by mem_ax *)
let apply_witness kind (s : Seq.t) t' tau r e =
  let present = FS.mem (Mem (t', tau, r)) s.ante in
  let sc = witness_schema kind present in
  let e =
    { e with i_st = ("?x", t') :: ("?t", tau) :: e.i_st; i_rl = [ ("?R", r) ] }
  in
  let _, leaves = instance sc e s in
  apply sc e s (List.map mem_ax leaves)

(** Right rules with a witness state: <alpha>R, and exists-alpha-R where the
    membership is not in the antecedent but derivable (a cut with it, closed by
    the membership axioms; Fig. 2 of Graetz 2027). *)
let witness_r (s : Seq.t) f t' =
  require_succ s f "witness R";
  match f with
  | Lab (tau, ExB (r, sg, phi)) when not (isQ f) ->
      witness_ok s t' tau r "exists-alpha-R";
      if FS.mem (Mem (t', tau, r)) s.ante then Kernel.witness_r s f t'
      else
        apply_witness "exists-alpha-R" s t' tau r
          { no_inst with i_fm = [ ("?P", ([ sg ], [], phi)) ] }
  | Lab (tau, Dia (r, phi)) ->
      witness_ok s t' tau r "<alpha>R";
      apply_witness "<alpha>R" s t' tau r
        { no_inst with i_fm = [ ("?P", ([], [], phi)) ] }
  | _ -> fail "witness R"

(** Left rules with a witness state: [alpha]L, forall-alpha-L. The principal
    formula stays. *)
let witness_l (s : Seq.t) f t' =
  require_ante s f "witness L";
  match f with
  | Lab (tau, Box (r, phi)) ->
      witness_ok s t' tau r "[alpha]L";
      apply_witness "[alpha]L" s t' tau r
        { no_inst with i_fm = [ ("?P", ([], [], phi)) ] }
  | Lab (tau, AllB (r, sg, phi)) ->
      witness_ok s t' tau r "forall-alpha-L";
      apply_witness "forall-alpha-L" s t' tau r
        { no_inst with i_fm = [ ("?P", ([ sg ], [], phi)) ] }
  | _ -> fail "witness L"

let forall_k_l_schema () =
  schema "forall-k-L" (fun () ->
      (* forall k. P(k) = !exists k. !P(k) *)
      let f = lab t_ (AllI (b0, plv (LV b0))) in
      let d1 = defn f in
      let ex = lab t_ (ExI (b0, Not (plv (LV b0))))
      and n = lab t_ (Not (plv (LV "?n"))) in
      let p = mk [ f; lab t_ (plv (LV "?n")) ] [] in
      ( "forall-k-L",
        mk [ f ] [],
        [ p ],
        unf f
          (unf d1
             (impl (defn d1)
                (fun s ->
                  by1
                    (Kernel.term_witness s ex (LV "?n"))
                    (unf n (impr (defn n) (prem 0 p))))
                close)) ))

(** forall-k-L with a rigid witness term; exists-k-R is primitive. *)
let term_witness (s : Seq.t) f t =
  match f with
  | Lab (tau, AllI (k, phi)) when FS.mem f s.ante ->
      if not (rigid_witness t) then fail "k-witness: term not rigid";
      apply (forall_k_l_schema ())
        {
          no_inst with
          i_st = [ ("?t", tau) ];
          i_lv = [ ("?n", t) ];
          i_fm = [ ("?P", ([], [ k ], phi)) ];
        }
        s []
  | _ -> Kernel.term_witness s f t

(* ------------------------------------------------------------------------- *)
(* prefix for a syntactic prefix                                             *)
(* ------------------------------------------------------------------------- *)

let rel_of_word w =
  match w with
  | [] -> REps
  | a :: w -> List.fold_left (fun r b -> RSeq (r, RLet b)) (RLet a) w

let prefix_schema v =
  schema
    ("prefix " ^ string_of_rel (rel_of_word v))
    (fun () ->
      let tv = st_word t_ v in
      let m = Mem (tv, t_, rel_of_word v) in
      let c = mk [ mkQ tv ] [] in
      let p = mk [ mkQ tv; mkQ t_ ] [] in
      ( "prefix",
        c,
        [ p ],
        cut_ m
          (leaf (mk [ mkQ tv ] [ m ]))
          (fun s -> by1 (Kernel.prefix s tv t_) (prem 0 p)) ))

(** prefix for a syntactic prefix (tau' = tau.v): a cut with tau' in tau.v,
    closed by the membership axioms. *)
let prefix (s : Seq.t) t' t =
  if FS.exists (function Mem (a, b, _) -> a = t' && b = t | _ -> false) s.ante
  then Kernel.prefix s t' t
  else (
    if not (Seq.hasQ s t') then fail "prefix: Q(%s) missing" (string_of_st t');
    let v =
      match st_suffix ~prefix:t t' with
      | Some v -> v
      | None -> fail "prefix: no membership"
    in
    if Seq.hasQ s t then fail "prefix: Q(%s) present" (string_of_st t);
    let sc = prefix_schema v in
    let e = inst_st [ ("?t", t) ] in
    let _, leaves = instance sc e s in
    apply sc e s (List.map mem_ax leaves))

(* ------------------------------------------------------------------------- *)
(* Modalities by their first letter                                          *)
(* ------------------------------------------------------------------------- *)

(* <alpha>P and [alpha]P for a relation alpha that is not a letter are split
   by the first letter of alpha: [alpha]P is the conjunction of P, if eps is
   in alpha, and of [l][beta_1]...[beta_n]P for the ways to begin alpha with
   the letter l (the partial derivatives of alpha); <alpha>P the dual
   disjunction. As [a*]P: P and [a][a*]P. *)

let is_letter = function RLet _ | RAny | RInner -> true | _ -> false
let modality dual r g = if dual then Dia (r, g) else Box (r, g)

(* the modalities in a schema, from primitive rules: [opened] goes to a new
   state (<r> in the antecedent, [r] in the succedent), [used] to a state x
   in t.r, with a derivation [m] of the membership *)
let forget fs (k : tac) : tac =
 fun s ->
  wk_to
    {
      Seq.ante = List.fold_right Seq.FS.remove fs s.Seq.ante;
      succ = List.fold_right Seq.FS.remove fs s.Seq.succ;
    }
    k s

let opened f x (k : tac) : tac =
  let go g k s =
    by1 (Kernel.binder_l ~fresh:x s g) (fun s -> by1 (q_var s x) k)
  in
  match f with
  | Lab (_, Dia _) -> unf f (go (defn f) (forget [ f ] k))
  | Lab (t, Box (r, p)) ->
      let d1 = defn f
      and dia = lab t (Dia (r, Not p))
      and n = lab (sv x) (Not p) in
      unf f
        (unf d1
           (impr (defn d1)
              (unf dia
                 (go (defn dia)
                    (unf n
                       (impl (defn n)
                          (forget [ f; d1; dia; n; defn n ] k)
                          close))))))
  | _ -> fail "opened"

let used f x (m : tac) (k : tac) : tac =
  match f with
  | Lab (t, Dia (r, _)) ->
      cut_
        (Mem (x, t, r))
        m
        (unf f (fun s -> by1 (Kernel.witness_r s (defn f) x) k))
  | Lab (t, Box (r, p)) ->
      let d1 = defn f and dia = lab t (Dia (r, Not p)) and n = lab x (Not p) in
      cut_
        (Mem (x, t, r))
        m
        (unf f
           (unf d1
              (impl (defn d1)
                 (unf dia (fun s ->
                      by1
                        (Kernel.witness_r s (defn dia) x)
                        (unf n
                           (impr (defn n) (forget [ d1; defn d1; dia; n ] k)))))
                 close)))
  | _ -> fail "used"

(* tau' in tau.alpha in the succedent, from the atoms of the antecedent *)
let member : tac =
 fun s ->
  match derivable_member s with
  | Some ((Mem (t', t, r) as g), m, atoms) ->
      wk_to (mk atoms [ g ]) (build_member atoms t' t r m) s
  | _ -> fail "member"

(* the first letter of the memberships x1 in t.r1, x2 in x1.r2, ...: [k]
   gets the sequents where r1 is a letter or no membership is left *)
let first_letter t (k : tac) : tac =
  let n = ref 0 in
  let fresh () =
    incr n;
    "?m" ^ string_of_int !n
  in
  let rec go : tac =
   fun s ->
    Smt.step ();
    (* an empty iteration *)
    if FS.exists (function Mem _ as f -> FS.mem f s.succ | _ -> false) s.ante
    then close s
    else
      match
        List.find_opt
          (function
            | Mem (_, t', r) -> t' = t && not (is_letter r) | _ -> false)
          (FS.elements s.ante)
      with
      | None -> k s
      | Some (Mem (_, _, r) as f) -> (
          match r with
          | REmpty -> ax (mem_empty_l s)
          | REps -> by1 (rep s f) (fun p -> wk_to (Seq.rem_ante f p) go p)
          | RSeq _ ->
              let v = fresh () in
              by1 (mem_l ~fresh:v s f) (fun s -> by1 (q_var s v) go)
          | RAlt _ -> by2 (mem_l s f) go go
          | RStar _ ->
              let v = fresh () in
              by2 (star_l ~fresh:v s f) go (fun s -> by1 (q_var s v) go)
          | _ -> fail "first letter")
      | Some _ -> assert false
  in
  go

(* the memberships from t on: x1 in t.r1, x2 in x1.r2, ... *)
let rec memberships t (s : Seq.t) =
  match
    List.find_opt
      (function Mem (x, t', _) -> t' = t && x <> t | _ -> false)
      (FS.elements s.ante)
  with
  | Some (Mem (x, _, r)) -> (x, r) :: memberships x s
  | _ -> []

let letter_parts : (string, form list) Hashtbl.t = Hashtbl.create 64

(** The parts of <r>P (dual) or [r]P, as formulas in ?P. *)
let parts dual r =
  let key = word_key r ^ if dual then "<" else "[" in
  match Hashtbl.find_opt letter_parts key with
  | Some l -> l
  | None ->
      let f = lab t_ (modality dual r p0) in
      let s = if dual then mk [ f ] [] else mk [] [ f ] in
      let acc = ref [] in
      let k s =
        let g =
          List.fold_right
            (fun (_, r) g -> modality dual r g)
            (memberships t_ s) p0
        in
        if not (List.mem g !acc) then acc := g :: !acc;
        PLeaf
      in
      ignore (opened f "?x" (first_letter t_ k) s);
      let l = List.rev !acc in
      Hashtbl.replace letter_parts key l;
      l

(* the side on which the modality goes to a new state: a premise for each
   part; on the other side: one premise with all parts *)
let letter_schema dual r left =
  schema
    (Printf.sprintf "letter %s%s%s" (word_key r)
       (if dual then "<" else "[")
       (if left then "L" else "R"))
    (fun () ->
      let f = lab t_ (modality dual r p0) in
      let gs = List.map (lab t_) (parts dual r) in
      let name =
        (if dual then "<alpha>" else "[alpha]")
        ^ (if left then "L" else "R")
        ^ " by letters"
      in
      let side fs = if left then mk fs [] else mk [] fs in
      if left = dual then
        let prems = List.map (fun g -> side [ g ]) gs in
        let leaf_ s =
          (* the part g of this case proves the goal *)
          let ms = memberships t_ s in
          let g =
            lab t_ (List.fold_right (fun (_, r) g -> modality dual r g) ms p0)
          in
          let rec index i = function
            | h :: hs -> if h = g then i else index (i + 1) hs
            | [] -> fail "part"
          in
          let i = index 0 gs in
          let rec along h = function
            | [] -> close
            | (x, _) :: ms -> (
                match h with
                | Lab (_, (Dia (_, p) | Box (_, p))) ->
                    used h x close (along (lab x p) ms)
                | _ -> fail "part")
          in
          if ms = [] then prem i (List.nth prems i) s
          else if left then cut_ g (along g ms) (prem i (List.nth prems i)) s
          else cut_ g (prem i (List.nth prems i)) (along g ms) s
        in
        (name, side [ f ], prems, opened f "?x" (first_letter t_ leaf_))
      else
        let q = mkQ t_ in
        let add_q (s : Seq.t) = Seq.add_ante [ q ] s in
        let p = add_q (side gs) in
        let rec all = function
          | [] -> prem 0 p
          | g :: rest ->
              (* f and the part g: go to the states of g, and use f there *)
              let n = ref 0 in
              let rec along h t =
                match h with
                | Lab (_, (Dia (_, b) | Box (_, b))) ->
                    incr n;
                    let x = "?y" ^ string_of_int !n in
                    opened h x (along (lab (sv x) b) (sv x))
                | _ -> used f t member close
              in
              if left then cut_ g (along g t_) (all rest)
              else cut_ g (all rest) (along g t_)
        in
        (name, add_q (side [ f ]), [ p ], all gs))

(** [f], a modality of a relation that is not a letter, by its first letters;
    with the parts of each premise. *)
let by_letter (s : Seq.t) f =
  match f with
  | Lab (tau, ((Dia (r, phi) | Box (r, phi)) as g)) when not (is_letter r) ->
      let dual = match g with Dia _ -> true | _ -> false in
      let left = FS.mem f s.ante in
      let e =
        {
          no_inst with
          i_st = [ ("?t", tau) ];
          i_fm = [ ("?P", ([], [], phi)) ];
        }
      in
      let rec inst = function
        | Dia (r, h) -> Dia (r, inst h)
        | Box (r, h) -> Box (r, inst h)
        | _ -> phi
      in
      let gs = List.map (fun g -> lab tau (inst g)) (parts dual r) in
      ( apply (letter_schema dual r left) e s [],
        if left = dual then List.map (fun g -> [ g ]) gs else [ gs ] )
  | _ -> fail "by letter"

(* <r>P in the succedent is [r]!P in the antecedent, exists<r> s. P is
   forall[r] s. !P: a cut with it *)
let dual_schema state =
  schema
    (if state then "exists R as forall L" else "<alpha>R as [alpha]L")
    (fun () ->
      let f =
        lab t_ (if state then ExB (rr, b0, pst (sv b0)) else Dia (rr, p0))
      in
      let g =
        lab t_
          (if state then AllB (rr, b0, Not (pst (sv b0))) else Box (rr, Not p0))
      in
      let p = mk [ g ] [] in
      (* g is !f: !! is simplified *)
      let d = defn g in
      let proof = unf g (unf d (impr (defn d) close)) in
      ( (if state then "exists-alpha-R (forall)" else "<alpha>R ([alpha])"),
        mk [] [ f ],
        [ p ],
        cut_ g proof (prem 0 p) ))

(** [f], <r>P or exists<r> s. P of the succedent, as a formula of the
    antecedent, which can be used at several states; with this formula. *)
let dual_r (s : Seq.t) f =
  require_succ s f "dual";
  let app state tau r ps phi =
    apply (dual_schema state)
      {
        no_inst with
        i_st = [ ("?t", tau) ];
        i_rl = [ ("?R", r) ];
        i_fm = [ ("?P", (ps, [], phi)) ];
      }
      s []
  in
  match f with
  | Lab (tau, Dia (r, phi)) ->
      (app false tau r [] phi, lab tau (Box (r, Not phi)))
  | Lab (tau, ExB (r, sg, phi)) when not (isQ f) ->
      (app true tau r [ sg ] phi, lab tau (AllB (r, sg, Not phi)))
  | _ -> fail "dual"

(* ------------------------------------------------------------------------- *)
(* Lemmas                                                                    *)
(* ------------------------------------------------------------------------- *)

(* Gamma => Delta from the n premises Gamma, Di => Delta and the last
   premise Gamma => D1, ..., Dn, Delta (an instance of the lemma): n cuts *)
let lemma_schema n =
  schema
    ("lemma " ^ string_of_int n)
    (fun () ->
      let d i = meta_sf ("?D" ^ string_of_int i) in
      let prems =
        List.init n (fun i -> mk [ d i ] []) @ [ mk [] (List.init n d) ]
      in
      let rec go i : tac =
        if i = n then prem n (List.nth prems n)
        else cut_ (d i) (go (i + 1)) (prem i (List.nth prems i))
      in
      ("lemma", mk [] [], prems, go 0))

(** A cut with a proved sequent G => D1, ..., Dn under a substitution: if G is
    contained in the antecedent, the premises are Gamma, Di => Delta for the Di
    not in Delta (n cuts; the last premise is closed by the lemma, subst and wk,
    Deriv.lemma). The result: those premises, and the derivation of the
    conclusion from derivations of them. *)
let lemma (s : Seq.t) name ~st ~lv : Seq.t list * (Deriv.t list -> Deriv.t) =
  let inst = Seq.subst ~st ~lv (lemma_seq name) in
  if not (FS.subset inst.ante s.ante) then
    fail "lemma %s: antecedent not present" name;
  let ds =
    List.filter (fun d -> not (FS.mem d s.succ)) (FS.elements inst.succ)
  in
  if ds = [] then
    let d = Deriv.lemma s name ~st ~lv in
    ([], fun _ -> d)
  else
    let sc = lemma_schema (List.length ds) in
    let e =
      {
        no_inst with
        i_sf = List.mapi (fun i d -> ("?D" ^ string_of_int i, d)) ds;
      }
    in
    let a = apply ~name:("lemma " ^ name) sc e s [] in
    let ps = List.map (fun (p, _, _) -> p) a.prems in
    let n = List.length ds in
    let d_inst = Deriv.lemma (List.nth ps n) name ~st ~lv in
    ( List.filteri (fun i _ -> i < n) ps,
      fun ds -> Deriv.rule s a (ds @ [ d_inst ]) )

(* ------------------------------------------------------------------------- *)
(* All schemas of fixed shape                                                *)
(* ------------------------------------------------------------------------- *)

(** Make (and so check) the schemas of every derived rule of fixed shape, and
    those of some shapes of the families (words, membership, lemmas); the
    schemas made so far, sorted by name. *)
let check_fixed () =
  List.iter
    (fun n -> ignore (prop_schema n))
    [ "/\\L"; "\\/L"; "!L"; "<->L"; "/\\R"; "\\/R"; "!R"; "<->R" ];
  let w = RSeq (RLet (L 1), RLet (L 2)) and general = RStar RAny in
  List.iter (fun r -> ignore (binder_l_schema "<alpha>L" r)) [ general; w ];
  ignore (binder_l_schema "exists" w);
  List.iter
    (fun r ->
      ignore (binder_r_schema "[alpha]R" r);
      ignore (binder_r_schema "forall-alpha-R" r))
    [ general; w ];
  ignore (binder_r_schema "forall-k-R" REps);
  List.iter
    (fun k -> List.iter (fun p -> ignore (witness_schema k p)) [ true; false ])
    [ "<alpha>R"; "exists-alpha-R"; "[alpha]L"; "forall-alpha-L" ];
  ignore (forall_k_l_schema ());
  ignore (prefix_schema [ L 0; L 2 ]);
  List.iter (fun n -> ignore (lemma_schema n)) [ 0; 1; 2; 3 ];
  let x = sv "x" and y = sv "y" in
  List.iter
    (fun (a, g) -> ignore (mem_ax (mk a [ g ])))
    [
      ([], Mem (st_word x [ L 1; L 2 ], x, w));
      ([], Mem (st_word x [ L 3; L 3 ], x, RStar (RLet (L 3))));
      ( [ Mem (y, x, RLet (L 0)) ],
        Mem
          ( st_word y [ L 3 ],
            x,
            RSeq (RLet (L 0), RAlt (RLet (L 3), RLet (L 4))) ) );
      ( [ Mem (y, x, RLet (L 3)) ],
        Mem (st_word y [ L 3 ], x, RStar (RLet (L 3))) );
    ];
  Hashtbl.fold (fun key sc acc -> (key, sc) :: acc) schemas []
  |> List.sort compare |> List.map snd
