(* Contracts of loops and recursive procedures (see contract_prover.mli).

   The contract of a recursive procedure F (or of one with a body
   specification),

     A -> psi,   A = &tar == F /\ <0>pre /\ [r]phi /\ ...,

   at any frame m of F, by the tableau. A node is a frame m of F with A, and
   with 0 <= t for the terms t of F. Its goal is psi. The tableau makes the
   nodes and the links; the theory chooses the calls and asks the questions.

   1. Terms: from the exit conditions of F and of the procedures executed on
      the way to the next call of F, and from variant assertions. The goal
      must hold directly where t < 0; then 0 <= t is assumed.
   2. Calls, in their order: the ways from m to the next frame y of a
      procedure with a contract in this assertion (a repeat is a call). Is t
      smaller at y than at m, or at least not larger? This is asked for the
      same procedure. For another one, the node at y keeps what the variants
      of F say of the calls below y ([r](t < @e t)): these are the variant
      assertions, and for each way back to F that leads through y, whether t
      gets smaller on it.
   3. The contract at y is proved by the tableau, by a link to a node, or else
      at a new node. Then it is assumed at y. If it is not proved, nothing is
      assumed, and [Symex_prover] executes the body of the call.
   4. The goal at m, with these assumptions, is one question.

   With a body specification of F (as of unknown code),

     A /\ R_1 /\ ... /\ R_k -> psi,   R_j = exists<0> e. [r](&tar == G /\ <0>c -> psi'),

   psi follows from the R_j. For each of them, the next frame y is any one in
   m.r that is a frame of G with c: what c says about t < @e t answers the
   question of 2. *)

open Ast
open Proof_helpers
module K = Derived
module D = Deriv
module FS = Seq.FS
module MP = Modal_prover

let tr fmt = trace_as "contracts" fmt
let uv = "_u"

(** The call graph: what a procedure can reach, also through unknown code. *)
let edges : (int * int) list ref = ref []

let reach n = Plan.reachable !K.prog !edges n
let recursive n = List.mem n (reach n)

type member = {
  p : Program.proc;
  a : form;
  psi : form;
  fixed : string list;
      (** the states that the contracts name from outside (a loop contract: the
          frame where the loop starts); they are the same at all nodes *)
  terms : (term * string) list;  (** with the lemma for t < 0 *)
  variants : Lemmas.about list;
  spec : string option;  (** the body specification, used as the body *)
}
(** A contract A -> psi of the procedure p that is to be proved, with what its
    nodes need. *)

let is_fixed m (t : st) =
  match t.base with SV v -> List.mem v m.fixed | Eps -> true

let ext = List.fold_left (fun (x : st) l -> x +/ l)
let contract_of m = Imp (m.a, m.psi)
let not_neg t (x : st) = norm_sf (Lab (eps, le (Num 0) (dist_t (x +/ L 0) t)))
let negative t (x : st) = norm_sf (Lab (eps, lt (dist_t (x +/ L 0) t) (Num 0)))

(* ------------------------------------------------------------------------- *)
(* The steps at a node                                                       *)
(* ------------------------------------------------------------------------- *)

(** The cases t < 0, by the lemma, and 0 <= t. *)
let rec signs x terms (s : Seq.t) k =
  match terms with
  | [] -> k s
  | (t, base) :: terms ->
      if FS.mem (not_neg t x) s.ante then signs x terms s k
      else
        let either =
          norm_sf
            (Lab
               ( eps,
                 Or
                   ( lt (dist_t (x +/ L 0) t) (Num 0),
                     le (Num 0) (dist_t (x +/ L 0) t) ) ))
        in
        let only f (p : Seq.t) =
          weaken p { p with succ = FS.singleton f } Symex_prover.at_known_states
        in
        let next (s : Seq.t) =
          if FS.mem (not_neg t x) s.ante then signs x terms s k
          else
            Lemmas.apply s base
              [ (uv, x) ]
              (function [] -> Some [] | _ -> None)
        in
        cut_with s (not_neg t x) ~first:(only (not_neg t x)) next |? fun () ->
        cut_with s either ~first:(only either) (fun s ->
            match try_ (fun () -> K.prop_l s either) with
            | Some a -> all s a next
            | None -> None)

(** What is said on the left of all states in m.r ([r]phi) is brought to the
    state ext x path, step by step ([Modal_prover.box_step]), but for the
    formulas [but]. *)
let rec carry ~but (x : st) path (s : Seq.t) k =
  match path with
  | [] -> k s
  | l :: path ->
      let y = x +/ l in
      let rec use used (s : Seq.t) =
        let here = function
          | Lab (t, Box _) as f
            when t = x && not (List.mem f used || List.mem f but) -> (
              match MP.box_step s f y (RLet l) with
              | Some (h, first) when not (Seq.equal (Seq.add_ante [ h ] s) s) ->
                  Some (f, h, first)
              | _ -> None)
          | _ -> None
        in
        match List.find_map here (Seq.ante s) with
        | Some (f, h, first) -> (
            let a = K.cut s h in
            match a.prems with
            | [ (p1, _, _); (p2, _, _) ] -> (
                match first p1 with
                | Some d1 ->
                    Option.map
                      (fun d2 -> D.rule s a [ d1; d2 ])
                      (use (f :: used) p2)
                (* what cannot be carried stays *)
                | None -> use (f :: used) s)
            | _ -> None)
        | None -> carry ~but y path s k
      in
      use [] s

(** Comparisons joined by /\ are split. *)
let rec comparisons old (s : Seq.t) k =
  match
    List.find_map
      (function
        | Lab (_, And _) as f when is_rigid_sf f && not (FS.mem f old) ->
            try_ (fun () -> K.prop_l s f)
        | _ -> None)
      (Seq.ante s)
  with
  | Some a -> all s a (fun s -> comparisons old s k)
  | None -> k s

(** The values of s that are not larger than one of the values [ts]. *)
let smaller ts (s : Seq.t) : MP.smaller =
  let there op t' t = FS.mem (Lab (eps, Cmp (op, t', t))) s.ante in
  List.concat_map
    (fun t ->
      List.filter_map
        (fun t' ->
          if there Lt t' t then Some (t, t', true)
          else if t = t' || there Le t' t then Some (t, t', false)
          else None)
        (MP.values s))
    ts

(** The letter of a call at line i of p: $ for the next iteration. *)
let call_letter (p : Program.proc) i =
  if Plan.loops p && i = Program.n_of p - 1 then Dollar else L i

(** The calls of procedures with a contract, through others without one. *)
let calls members (p : Program.proc) =
  let member h = List.find_opt (fun m -> m.p.id = h) members in
  let rec from (p : Program.proc) seen =
    List.concat_map
      (fun (i, h) ->
        let l = call_letter p i in
        match member h with
        | Some m -> [ ([ l ], m) ]
        | None when Program.declared !K.prog h && not (List.mem h seen) ->
            List.map
              (fun (path, m) -> (l :: path, m))
              (from (Program.find_proc !K.prog h) (h :: seen))
        | None -> [])
      (Plan.call_lines p)
  in
  from p []

(** The parts of A at x. *)
let rec conjs = function And (a, b) -> conjs a @ conjs b | g -> [ g ]

let parts m x = List.map (fun g -> lab x g) (conjs m.a)

(** What is known at a node m about the frame x: A and 0 <= t, without what the
    variants say. *)
let about_frame m (x : st) (s : Seq.t) =
  let parts = parts m x in
  let own (t : st) = is_fixed m t || t.base = x.base in
  List.filter
    (fun f ->
      match f with
      | Mem _ -> false
      | Lab (t, _) when not (is_rigid_sf f) ->
          if isQ f then own t else List.mem f parts
      | _ -> List.for_all own (st_occ_sf f))
    (Seq.ante s)

(** The variants of m are assumed at x: [r](t < t0), t0 the value at x. *)
let assume_variants m x facts (s : Seq.t) k =
  let rec go vs (s : Seq.t) =
    match vs with
    | [] -> k s
    | ({ name = n; form = f; _ } : Lemmas.about) :: vs -> (
        let proved =
          match f with
          | Imp (a, b) -> (
              let q = Seq.mk facts [ lab x b ] in
              match
                try_ (fun () -> K.lemma q n ~st:[ (Lemmas.wv, x) ] ~lv:[])
              with
              | Some ([ p ], l) ->
                  Option.bind
                    (try_ (fun () -> K.imp_l p (lab x f)))
                    (fun i ->
                      all p i (fun p ->
                          by_axiom p |? fun () ->
                          Basic_assertions.prove
                            { p with succ = FS.singleton (lab x a) }
                          |> fun d ->
                          Option.bind d (fun d ->
                              weaken p d.D.seq (fun _ -> Some d)))
                      |> Option.map (fun d -> (lab x b, q, l [ d ])))
              | _ -> None)
          | _ -> None
        in
        match proved with
        | None ->
            tr "variant %s: not at %s" n (string_of_st x);
            go vs s
        | Some (b, q, d) ->
            cut_with s b ~first:(fun p -> weaken p q (fun _ -> Some d))
            @@ fun s ->
            let rec open_ f s =
              match f with
              | Lab (_, And _) -> one_of (K.prop_l s f) s
              | Lab (_, ExB (RLet (L 0), _, _)) ->
                  one_of (K.binder_l ~fresh:(fresh s "r") s f) s
              | _ -> go vs s
            and one_of a s =
              all s a (fun s' ->
                  match
                    FS.elements (FS.diff s'.ante s.Seq.ante)
                    |> List.filter (fun f -> not (isQ f))
                  with
                  | [ f ] -> open_ f s'
                  | _ -> go vs s')
            in
            open_ b s)
  in
  go m.variants s

(* ------------------------------------------------------------------------- *)
(* Body specifications                                                       *)
(* ------------------------------------------------------------------------- *)

(** The goal \@x psi by the body specification: [k] proves the goal of each R_j,
    at a frame y of G in x.r. *)
let by_spec name x (s : Seq.t) k =
  let rec premise (s : Seq.t) =
    Symex_prover.at_known_states s |? fun () ->
    match FS.elements s.succ with
    | [ (Lab (_, And _) as f) ] when not (is_rigid_sf f) ->
        all s (K.prop_r s f) premise
    | [ (Lab (t, ExB (RLet (L 0), _, _)) as f) ] when t = x && not (isQ f) ->
        Basic_assertions.known_state (x +/ L 0) s (fun s ->
            match try_ (fun () -> K.witness_r s f (x +/ L 0)) with
            | Some a ->
                all s a (fun s ->
                    premise { s with succ = FS.remove f s.succ } |> fun d ->
                    Option.bind d (fun d -> weaken s d.D.seq (fun _ -> Some d)))
            | None -> None)
    | [ (Lab (t, Box (_, Imp (ga, _))) as f) ] when t = x -> (
        let v = fresh s "y" in
        match (Plan.pre_proc ga, try_ (fun () -> K.binder_r ~fresh:v s f)) with
        | Some g, Some a ->
            let y = sv v in
            all s a @@ fun s ->
            step_by s (fun s ->
                K.imp_r s
                  (List.find
                     (function Lab (_, Imp _) -> true | _ -> false)
                     (Seq.succ s)))
            @@ fun s ->
            antecedent y s @@ fun s -> comparisons FS.empty s (k g y)
        | _ -> None)
    | _ -> Basic_assertions.prove s
  in
  Lemmas.apply s name
    [ (Lemmas.wv, x) ]
    (function
      | [ p ] -> (
          match FS.elements (FS.diff p.ante s.ante) with
          | [ f ] -> (
              match try_ (fun () -> K.imp_l p f) with
              | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; _ } as a) ->
                  let only = { p1 with succ = FS.diff p1.succ s.succ } in
                  let only = if FS.is_empty only.succ then p1 else only in
                  Option.bind (weaken p1 only premise) (fun d1 ->
                      Option.map
                        (fun d2 -> [ D.rule p a [ d1; d2 ] ])
                        (by_axiom p2 |? fun () -> Basic_assertions.prove p2))
              | _ -> None)
          | _ -> None)
      | _ -> None)

(** A goal about frames inside a frame [own]: hypotheses R_j of a body
    specification, each by exists-alpha-R with the witness [own].0 ([Q] of it by
    a basic dependent assertion, rule frame), [alpha]R with a fresh frame sigma
    and the contract of G_j at sigma (->L); the propositional steps between
    them, and id. A contract is used once at a frame, as its consequent stays in
    the sequent, and not again to prove its own antecedent at a frame further
    inside: that would need the same antecedent there, without end ([used]: the
    contracts with the frame, or with none in the proof of their antecedent). *)
let by_contracts ~(own : st) =
  let lemmas_of g =
    List.filter_map
      (fun (c : Lemmas.contract) ->
        if c.cproc = Some g then Some c.cname else None)
      (Lemmas.contracts ())
  in
  let rec go used (s : Seq.t) : D.t option =
    Smt.step ();
    Symex_prover.at_known_states s |? fun () ->
    (* at a frame sigma (not w) of a procedure with a
         contract: the contract at sigma, then ->L *)
    let by_contract () =
      FS.elements s.succ
      |> List.find_map (function
        | Lab (x, _) when x <> own && Seq.hasQ s x -> (
            match K.tar_of s x with
            | Some g ->
                List.find_map
                  (fun cn ->
                    match
                      if List.mem (cn, Some x) used || List.mem (cn, None) used
                      then None
                      else
                        try_ (fun () ->
                            K.lemma s cn ~st:[ (Lemmas.wv, x) ] ~lv:[])
                    with
                    | Some ([ p1 ], a1) -> (
                        match FS.elements (FS.diff p1.ante s.ante) with
                        | [ h ] when FS.mem h s.succ ->
                            Option.map (fun d -> a1 [ d ]) (by_axiom p1)
                        | [ (Lab (_, Imp _) as h) ] -> (
                            match try_ (fun () -> K.imp_l p1 h) with
                            | Some a2 ->
                                Option.map
                                  (fun d -> a1 [ d ])
                                  (all p1 a2 (fun p ->
                                       go
                                         (( cn,
                                            if FS.equal p.succ p1.succ then
                                              Some x
                                            else None )
                                         :: used)
                                         p))
                            | None -> None)
                        | _ -> None)
                    | _ -> None)
                  (lemmas_of g)
            | None -> None)
        | _ -> None)
    in
    by_contract () |? fun () ->
    (* the invertible steps *)
    let app f = Option.map (of_app s) (try_ f) in
    let step =
      FS.elements s.succ
      |> List.find_map (function
        | Lab (_, Imp _) as g -> app (fun () -> K.imp_r s g)
        | Lab (_, And _) as g -> app (fun () -> K.prop_r s g)
        | Lab (t, (ExB (RLet (L 0), _, _) | Dia (RLet (L 0), _))) as g
          when Seq.hasQ s (t +/ L 0) ->
            app (fun () -> K.witness_r s g (t +/ L 0))
        | Lab (t, (ExB (RLet (L 0), _, _) | Dia (RLet (L 0), _))) -> (
            (* Q(t.0), the witness, by a basic dependent
                    assertion (rule frame) *)
            match K.tar_of s t with
            | Some g -> (
                match
                  Basic_assertions.prove_named ~label:".frame"
                    (Seq.mk [ mkQ t; K.tar_eq t g ] [ mkQ (t +/ L 0) ])
                with
                | Some n -> try_ (fun () -> K.lemma s n ~st:[] ~lv:[])
                | None -> None)
            | None -> None)
        | Lab (_, Box _) as g ->
            app (fun () -> K.binder_r ~fresh:(fresh s "r") s g)
        | _ -> None)
      |> fun o ->
      o |? fun () ->
      FS.elements s.ante
      |> List.find_map (function
        | Lab (_, (And _ | Not _)) as g when not (Ast.is_rigid_sf g) ->
            app (fun () -> K.prop_l s g)
        | _ -> None)
    in
    match step with Some st -> all_of st (go used) | None -> None
  in
  go

(* ------------------------------------------------------------------------- *)
(* The theory                                                                *)
(* ------------------------------------------------------------------------- *)

(** The procedures whose contract could not be assumed at a next frame (no value
    gets smaller on the way there): the questions to [Symex_prover] below do not
    enter them again. Unrolling them would end only if the branches decide the
    number of iterations, and the other steps of the order of the attempts
    (doc/qda/strategy.md) are left for that. *)
let not_entered : int list ref = ref []

(** 2. to 4. at the node x, a frame of m with A and 0 <= t: the contracts of the
    next calls are assumed, then [k] proves the goal. [prove] proves a sequent
    at a new node, or by a link. *)
let at_node members prove m x (s : Seq.t) k =
  let goal = FS.elements s.succ and here = MP.values s in
  let facts = about_frame m x s in
  (* the contract of m' is assumed at y, if it is proved there *)
  let rec assuming facts path m' y (s : Seq.t) ~yes ~no =
    let contract = lab y (contract_of m') in
    match try_ (fun () -> K.cut s contract) with
    | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; _ } as cut) -> (
        let p = { p1 with succ = FS.singleton contract } in
        match weaken p1 p (next_frame facts path m' y) with
        | Some d ->
            Option.map (fun d2 -> D.rule s cut [ d; d2 ]) (yes contract p2)
        | None when m'.spec = None ->
            tr "no contract at %s of %s, not entered again" (string_of_st y)
              m'.p.name;
            let saved = !not_entered in
            not_entered := m'.p.id :: saved;
            Fun.protect
              ~finally:(fun () -> not_entered := saved)
              (fun () -> no s)
        | None ->
            tr "no contract at %s of %s" (string_of_st y) m'.p.name;
            no s)
    | _ -> no s
  (* the contract of m' at the next frame y; path: from x to y, if this is a
     word *)
  and next_frame facts path m' y (s : Seq.t) =
    step_by s (fun s -> K.imp_r s (List.hd (Seq.succ s))) @@ fun s ->
    antecedent y s @@ fun s ->
    Basic_assertions.known_state y s @@ fun s ->
    Basic_assertions.known_state (y +/ L 0) s @@ fun s ->
    let compared =
      if m'.p.id = m.p.id || m.spec <> None || m'.spec <> None then
        List.filter (fun (t, _) -> List.mem_assoc t m'.terms) m.terms
      else []
    in
    let rec compare_all ts (s : Seq.t) k =
      match ts with
      | [] -> k s
      | (t, _) :: ts -> (
          let holds c =
            let f =
              norm_sf (Lab (eps, c (dist_t (y +/ L 0) t) (dist_t (x +/ L 0) t)))
            in
            let q = Seq.mk (mkQ (y +/ L 0) :: facts) [ f ] in
            Option.map (fun d -> (f, q, d)) (Basic_assertions.ask q)
          in
          match holds lt |? fun () -> holds le with
          | Some (f, q, d) ->
              cut_with s f
                ~first:(fun p -> weaken p q (fun _ -> Some d))
                (fun s -> compare_all ts s k)
          | None -> compare_all ts s k)
    in
    compare_all compared s @@ fun s ->
    let old = s.ante in
    let carried s k =
      match path with
      | Some path -> carry ~but:(facts @ parts m' y) x (path @ [ L 0 ]) s k
      | None -> k s
    in
    carried s @@ fun s ->
    comparisons old s @@ fun s ->
    signs y m'.terms s @@ fun s ->
    (* what gets smaller is for the links, not for the sequent at y *)
    let below = MP.under s y in
    let comparison = function
      | Lab (_, Cmp (Le, Num 0, _)) -> false
      | f ->
          is_rigid_sf f
          && (not (isQ f))
          && List.exists below (st_occ_sf f)
          && List.exists (fun t -> not (is_fixed m t || below t)) (st_occ_sf f)
    in
    weaken s
      { s with ante = FS.filter (fun f -> not (comparison f)) s.ante }
      (prove y (smaller here s))
  in
  let rec go assumed calls (s : Seq.t) =
    match calls with
    | [] -> weaken s (Seq.mk (facts @ assumed) goal) k
    | (path, m') :: calls ->
        assuming (facts @ assumed) (Some path) m' (ext x path) s
          ~yes:(fun c -> go (c :: assumed) calls)
          ~no:(go assumed calls)
  in
  match m.spec with
  | None -> assume_variants m x facts s (go [] (calls members m.p))
  | Some spec ->
      by_spec spec x s (fun g y (s : Seq.t) ->
          let close_ (s : Seq.t) =
            by_contracts ~own:x [] s |? fun () -> Basic_assertions.prove s
          in
          match List.find_opt (fun m' -> m'.p.id = g) members with
          | Some m' ->
              assuming (Seq.ante s) None m' y s
                ~yes:(fun _ -> close_)
                ~no:close_
          | None -> close_ s)

(** The program as the theory of the tableau, for contracts. *)
let theory members : MP.theory =
  let add moment (s : Seq.t) k =
    match (moment : MP.moment) with
    | Node (x, prove) ->
        at_node members prove
          (List.find (fun m -> K.tar_of s x = Some m.p.id) members)
          x s k
    | _ -> k s
  in
  let prove s = Basic_assertions.ask ~no_reentry:!not_entered s in
  { owns = (fun _ -> true); add; prove; modal = true }

(* ------------------------------------------------------------------------- *)
(* The contracts of an assertion                                             *)
(* ------------------------------------------------------------------------- *)

(** The contracts &tar == F /\ ... -> psi of f, joined by /\ or with the same
    psi for several procedures (&tar == F \/ &tar == G -> psi). *)
let contracts_of (f : form) =
  let rec procs = function
    | Or (a, b) ->
        Option.bind (procs a) (fun x -> Option.map (( @ ) x) (procs b))
    | Cmp (Eq, Tar, Num n) | Cmp (Eq, Num n, Tar) -> Some [ n ]
    | _ -> None
  in
  let one = function
    | Imp (a, psi) -> (
        let cs = conjs a in
        match
          List.find_map
            (function
              | Or _ as g -> Option.map (fun ns -> (g, ns)) (procs g)
              | _ -> None)
            cs
        with
        | Some (g, ns) ->
            List.map
              (fun n ->
                Some
                  ( n,
                    conj (Cmp (Eq, Tar, Num n) :: List.filter (( <> ) g) cs),
                    psi ))
              ns
        | None -> [ Option.map (fun n -> (n, a, psi)) (Plan.pre_proc a) ])
    | _ -> [ None ]
  in
  let all = List.concat_map one (conjs f) in
  let simple (n, a, _) =
    (Program.declared !K.prog n
    || Program.is_extern !K.prog n
    || List.mem_assoc n !edges)
    && List.for_all
         (function
           | Cmp (Eq, (Tar | Num _), (Tar | Num _))
           | Dia (RLet (L 0), _)
           | Box _ ->
               true
           | _ -> false)
         (conjs a)
  in
  if List.for_all (function Some c -> simple c | None -> false) all then
    Some (List.map Option.get all)
  else None

(** The ways from p to the next frame of the procedure [target], read off the
    program: what is repeated in between is a star. [avail]: the procedures that
    they may lead through. *)
let rec ways (p : Program.proc) target avail : rel list =
  let seq a b = if b = REps then a else RSeq (a, b) in
  List.concat_map
    (fun (i, h) ->
      let l = RLet (call_letter p i) in
      if h = target then [ l ]
      else if List.mem h avail then
        let q = Program.find_proc !K.prog h
        and avail = List.filter (( <> ) h) avail in
        let again =
          match ways q h avail with
          | [] -> None
          | r :: rs ->
              Some (RStar (List.fold_left (fun a b -> RAlt (a, b)) r rs))
        in
        List.map
          (fun r -> seq l (match again with Some a -> seq a r | None -> r))
          (ways q target avail)
      else [])
    (Plan.call_lines p)

(** A procedure on a cycle with the contracts cs that has a body specification
    gets the contract that this gives, as long as none is proved. *)
let specified (cs : (int * form * form) list) =
  let on_cycle h =
    List.exists
      (fun (n, _, _) -> List.mem h (reach n) && List.mem n (reach h))
      cs
  in
  List.filter_map
    (fun (name, (b : Plan.body_spec)) ->
      let h = b.bproc in
      let proved =
        List.exists
          (fun (c : Lemmas.contract) ->
            c.cproc = Some h && (not c.cself) && c.cname <> name
            && c.cname <> "call." ^ name)
          (Lemmas.contracts ())
      in
      if List.exists (fun (n, _, _) -> n = h) cs || proved || not (on_cycle h)
      then None
      else
        Some
          ( h,
            conj
              (Cmp (Eq, Tar, Num h)
              :: (if b.bpre = Tru then [] else [ Dia (RLet (L 0), b.bpre) ])),
            b.bpsi ))
    (Lemmas.specifications ())

(** The contract A -> psi of n, one of those of the procedures [group], with its
    terms: those for which it holds directly where t < 0. *)
let member ~fixed ~group (n, a, psi) =
  let u = sv uv and p = Program.find_proc !K.prog n in
  let variants =
    List.filter (fun (v : Lemmas.about) -> v.proc = n) (Lemmas.variants ())
  in
  let spec = Lemmas.specification n in
  let on_way h =
    h = n
    || (spec <> None || not (List.mem h group))
       && List.mem h (reach n)
       && List.mem n (reach h)
  in
  let candidates =
    let exits =
      List.concat_map
        (fun (q : Program.proc) -> if on_way q.id then Plan.variants q else [])
        (p :: List.filter (fun (q : Program.proc) -> q.id <> n) !K.prog.procs)
    in
    let in_spec =
      match spec with
      | Some (_, b) ->
          List.concat_map
            (fun (r : Plan.rely) -> Plan.smaller r.re r.rc)
            b.brelies
      | None -> []
    in
    List.fold_left
      (fun ts t -> if List.mem t ts then ts else ts @ [ t ])
      []
      (List.concat_map
         (fun (v : Lemmas.about) -> Plan.variant_terms v.form)
         variants
      @ in_spec @ exits)
    |> List.filter (function Num _ -> false | _ -> true)
  in
  let spec = Option.map fst spec in
  let opened =
    let s = Seq.mk [ mkQ u; mkQ (u +/ L 0) ] [ lab u (Imp (a, psi)) ] in
    match
      step_by s
        (fun s -> K.imp_r s (List.hd (Seq.succ s)))
        (fun s -> antecedent u s (fun s -> Some (D.open_ s)))
    with
    | Some d -> D.open_leaves d
    | None -> []
  in
  (* the lemma for t < 0 *)
  let base t =
    let label = ".base." ^ p.name in
    match (opened, spec) with
    | [ s ], Some spec ->
        Option.bind
          (by_spec spec u
             (Seq.add_ante [ negative t u ] s)
             (fun _ _ s -> Basic_assertions.prove s))
          (fun d ->
            let l = Basic_assertions.new_name label in
            if Lemmas.register_cyclic l d then Some (t, l) else None)
    | [ s ], None ->
        (* no call of the recursion is executed *)
        let no_reentry =
          List.filter recursive (n :: List.filter on_way (reach n))
        in
        Option.map
          (fun l -> (t, l))
          (Basic_assertions.prove_named ~no_reentry ~label
             (Seq.add_ante [ negative t u ] s))
    | _ -> None
  in
  let terms = List.filter_map base candidates in
  tr "%s with terms %s" p.name
    (String.concat ", " (List.map (fun (t, _) -> string_of_term t) terms));
  { p; a; psi; fixed; terms; variants; spec }

(** What gets smaller on the ways from m back to m through other procedures with
    a contract, as variant assertions. *)
let with_ways name members m =
  let n = m.p.id in
  let inside =
    List.filter (fun h -> h <> n && List.mem n (reach h)) (reach n)
  in
  let rel path =
    List.fold_right
      (fun l r ->
        let l = RLet l in
        if r = REps then l else RSeq (l, r))
      path REps
  in
  let direct =
    List.filter_map
      (fun (path, m') -> if m'.p.id = n then Some (rel path) else None)
      (calls members m.p)
  in
  let on_way r (t, _) =
    let prove c =
      let f =
        Imp
          ( m.a,
            ExB
              ( RLet (L 0),
                "e",
                Box (RSeq (r, RLet (L 0)), c t (AtT (sv "e", t))) ) )
      in
      let l =
        Printf.sprintf "way.%s.%s.%s.%s" name m.p.name (string_of_rel r)
          (string_of_form (c t t))
      in
      match
        if Iteration_prover.has_iterations f then Iteration_prover.prove f
        else Basic_assertions.question (Lemmas.general f)
      with
      | Some d when Lemmas.register_cyclic l d ->
          Some { Lemmas.name = l; proc = n; form = f }
      | _ -> None
    in
    prove lt |? fun () -> prove le
  in
  let ways =
    List.filter (fun r -> not (List.mem r direct)) (ways m.p n inside)
  in
  {
    m with
    variants =
      m.variants
      @ List.concat_map (fun r -> List.filter_map (on_way r) m.terms) ways;
  }

(** The contracts cs at any frame: Q(w) => \@w(A -> psi), for each. *)
let prove_all name (cs : (int * form * form) list) : (form * D.t) list option =
  let all = cs @ specified cs in
  let fixed =
    List.concat_map (fun (_, a, psi) -> fst (fv_form a) @ fst (fv_form psi)) all
  in
  let group = List.map (fun (n, _, _) -> n) all in
  let members = List.map (member ~fixed ~group) all in
  let members = List.map (with_ways name members) members in
  let prove = MP.prover (theory members) and w = sv Lemmas.wv in
  let at_any_frame m =
    let f = contract_of m in
    let d =
      step_by (Lemmas.general f) (fun s -> K.imp_r s (List.hd (Seq.succ s)))
      @@ fun s ->
      antecedent w s @@ fun s ->
      Basic_assertions.known_state (w +/ L 0) s @@ fun s ->
      signs w m.terms s (prove w)
    in
    match d with
    | Some d when D.check d -> Some (f, d)
    | _ ->
        tr "no proof for %s" m.p.name;
        None
  in
  let rec each = function
    | [] -> Some []
    | m :: ms ->
        Option.bind (at_any_frame m) (fun d ->
            Option.map (fun ds -> d :: ds) (each ms))
  in
  each (List.filteri (fun i _ -> i < List.length cs) members)

(** The contracts in f, if one is about a procedure that can reach itself, or
    that has a body specification. What holds in all iterations or nested calls
    ([r*]p) is no contract, but an invariant ([Iteration_prover]). *)
let contracts_in (f : form) =
  match contracts_of f with
  | Some cs
    when List.exists
           (fun (n, _, _) -> recursive n || Lemmas.specification n <> None)
           cs
         && not (List.for_all (fun (n, _, psi) -> Plan.about_iterations psi) cs)
    ->
      Some cs
  | _ -> None

(** f from its contracts. *)
let directly name (f : form) =
  Option.bind (contracts_in f) @@ fun cs ->
  Option.bind (prove_all name cs) @@ function
  | [ (g, d) ] when g = f -> Some d
  | ds ->
      let w = sv Lemmas.wv in
      let rec cut_all ds (s : Seq.t) =
        match ds with
        | [] -> MP.prover Basic_assertions.values w s
        | (g, d) :: ds ->
            cut_with s (lab w g)
              ~first:(fun p -> weaken p d.D.seq (fun _ -> Some d))
              (cut_all ds)
      in
      cut_all ds (Lemmas.general f)

(** The contract of a procedure G at the calls of it on the way r from F: &tar
    == F /\ ... -> exists<0> p. [r](&tar == G /\ ... -> psi), which may name the
    values of F at p. It is proved for any frame of G and any state p. *)
let at_call name (f : form) =
  let rec inner = function
    | ExB (RLet (L 0), _, g) | Box (_, g) -> inner g
    | g -> g
  in
  match f with
  | Imp (_, ((ExB _ | Box _) as g)) when inner g <> g -> (
      let c = inner g in
      Option.bind (contracts_in c) @@ fun cs ->
      Option.bind (prove_all name cs) @@ fun ds ->
      match ds with
      | [ (c', d) ] when c' = c ->
          let w = sv Lemmas.wv in
          let n = "inner." ^ name in
          Lemmas.register n (Lemmas.general c) (Cyclic d);
          (* to the frame x of G, with the states the names stand for *)
          let rec go names x g (s : Seq.t) =
            match (g, Seq.succ s) with
            | ExB (RLet (L 0), p, g'), [ f ] ->
                let e = x +/ L 0 in
                Basic_assertions.known_state e s (fun s ->
                    match try_ (fun () -> K.witness_r s f e) with
                    | Some a ->
                        all s a (fun s' ->
                            let s1 = { s' with succ = FS.remove f s'.succ } in
                            weaken s' s1 (go ((p, e) :: names) x g'))
                    | None -> None)
            | Box (r, g'), [ f ] ->
                let v = fresh s "y" in
                let y =
                  match K.word_of r with
                  | Some u -> st_append x u
                  | None -> sv v
                in
                step_by s (fun s -> K.binder_r ~fresh:v s f) (go names y g')
            | _ ->
                Lemmas.apply s n ((Lemmas.wv, x) :: names) (function
                  | [] -> Some []
                  | [ p ] -> Option.map (fun d -> [ d ]) (by_axiom p)
                  | _ -> None)
          in
          step_by (Lemmas.general f)
            (fun s -> K.imp_r s (List.hd (Seq.succ s)))
            (go [] w g)
      | _ -> None)
  | _ -> None

let prove name f = at_call name f |? fun () -> directly name f

let joined f =
  match contracts_of f with
  | Some (_ :: _ :: _ as cs) -> List.map (fun (_, a, psi) -> Imp (a, psi)) cs
  | _ -> []
