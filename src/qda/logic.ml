(* The cyclic prover: derives the assertions from basic dependent
   assertions, independently of the program.

   A derivation built here contains only logical rules and lemma
   applications ([Kernel.Logical], [Kernel.Lemma]); it never applies a
   program rule (Fig. 4 of [1]). Whatever depends on the program is a
   basic dependent assertion: a leaf of the search, weakened to the
   formulas that matter, with the contracts of the callees as hypotheses,
   proved by [Symex] without back-links. It is registered as a lemma and
   closes the leaf by a lemma application. All cycles are here.

   All cycles are made by [Modal_tableau], with the program as its theory,
   given here. There are two kinds of them:

   - over the iterations, for invariants (Lemma 8.1 of [1]): a state gets
     closer ("The program as the theory of the tableau" below);

   - over the calls (a repeat is one), for the contracts of loops and
     recursive procedures: a value gets smaller ("The contract of a recursive
     procedure" below; it goes back to the recursion scheme of Sect. 8.2 of
     [1]).

   The assertions are proved in the order of the file. Each is proved for any
   frame, if possible; then it is a contract, a hypothesis of the basic
   dependent assertions that come later.

   References [n] are those of src/qda/README.md. *)

open Ast
module K = Derived
module MT = Modal_tableau
module D = Deriv
module FS = Seq.FS

let trace = ref false
let tr fmt = Printf.ksprintf (fun s -> if !trace then prerr_endline ("[logic] " ^ s)) fmt
let try_ = Symex.try_
let fresh = Symex.fresh
let ( |? ) a b = match a with Some _ -> a | None -> b ()
let lab = K.lab

(* ------------------------------------------------------------------------- *)
(* Lemmas                                                                    *)
(* ------------------------------------------------------------------------- *)

type origin = Basic of D.t | Cyclic of D.t | Assumed

type lemma = {
  name : string;
  seq : Seq.t;
  origin : origin;
  hyps : (string * (string * st) list) list;  (** the lemmas that give hypotheses *)
}

let proved : (string, lemma) Hashtbl.t = Hashtbl.create 64
let order : string list ref = ref []

let register name seq origin hyps =
  (match origin with
  | Basic d | Cyclic d ->
      if not (Seq.equal seq d.D.seq) then failwith ("register " ^ name ^ ": the derivation is of another sequent");
      D.register_lemma name d
  | Assumed -> K.assume_lemma name seq);
  Hashtbl.replace proved name { name; seq; origin; hyps };
  order := name :: !order

(** Lemmas that give hypotheses, with the frame variable and the procedure. *)
type contract = {
  cname : string;
  cproc : int;
  cframe : string;
  cself : bool;
      (** also at the frames of the procedure itself: variant assertions and
          contracts of the frames below, which only add facts *)
}

(** Body specifications (Plan.body_spec_of). *)
type rely = Plan.rely = { rg : int; re : string; rr : rel; rga : form; rc : form; rpsi : form }

type body_spec = Plan.body_spec = { bproc : int; bform : form; bpre : form; bpsi : form; brelies : rely list }

let body_spec_of (f : form) : body_spec option = Plan.body_spec_of !K.prog f

(** The procedures that the body specifications of the input let their
    procedure call (the edges of the call graph through unknown code),
    known before the proofs. *)
let rely_edges : (int * int) list ref = ref []

(** The body specifications proved or assumed so far, with their lemmas
    Q(w) => @w phi. *)
let bodies_given : (string * body_spec) list ref = ref []

let body_given id = List.find_opt (fun (_, b) -> b.bproc = id) !bodies_given

let contracts : contract list ref = ref []


(* ------------------------------------------------------------------------- *)
(* Basic dependent assertions                                                *)
(* ------------------------------------------------------------------------- *)

let basic_cache : (string, string option) Hashtbl.t = Hashtbl.create 64
let basic_ctr = ref 0

(* statistics (cyclist qda prove --stats): basic dependent assertions and Cyclist's searches *)
let st_basic_hits = ref 0
let st_basic_misses = ref 0
let st_basic_alpha = ref 0  (* misses whose sequent was seen with other state names *)
let st_basic_failed = ref 0
let st_symex_time = ref 0.0
let st_alpha_seen : (string, unit) Hashtbl.t = Hashtbl.create 64
let erase_states (s : string) =
  (* the sequent text with the names of state variables (_x, _x0, r12, ...) erased *)
  Str.global_replace (Str.regexp "\\(_[a-z][a-z0-9]*\\|\\br[0-9]+\\)") "_" s
let prefix_name = ref "basic"

(** The formulas that matter for the succedent: rigid formulas,
    hypotheses, labeled formulas, and Q(x) and the memberships (but those
    of a star) for the states whose base occurs elsewhere. *)
let relevant (s : Seq.t) =
  let bases_of f = List.map (fun (t : st) -> t.base) (st_occ_sf f) in
  let others = FS.filter (fun f -> not (isQ f)) s.ante |> FS.filter (function Mem _ -> false | _ -> true) in
  let bases = List.concat_map bases_of (FS.elements s.succ @ FS.elements others) in
  let bases = Eps :: bases in
  (* and the bases that a membership t1 in t2.r (r not a star) with t1
     relevant leads to: where t1 is (a membership whose t1 occurs nowhere
     else is left out, as a state that only the search introduced) *)
  let links = FS.fold (fun f acc -> match f with Mem (t1, t2, r) when (match r with RStar _ -> false | _ -> true) -> (t1.base, t2.base) :: acc | _ -> acc) s.ante [] in
  let rec close bs =
    let bs' = List.fold_left (fun bs (a, b) -> if List.mem a bs && not (List.mem b bs) then b :: bs else bs) bs links in
    if List.length bs' = List.length bs then bs else close bs'
  in
  let bases = close bases in
  let keep f =
    match f with
    (* a state x in t.(any* ) of a goal: the frames below t, split by
       Symex (doc/strategy.md, "Frames below a frame") *)
    | Mem (t1, t2, r) when t1.path = [] && (match r with RStar _ | RSeq _ -> true | _ -> false)
                           && FS.exists (fun g -> List.exists (fun (x : st) -> x.base = t1.base) (st_occ_sf g)) s.succ ->
        List.mem t2.base bases
    | Mem (t1, t2, r) -> (match r with RStar _ -> false | _ -> List.mem t1.base bases && List.mem t2.base bases)
    | _ when isQ f -> ( match destQ f with Some t -> List.mem t.base bases | None -> false)
    | _ -> true
  in
  Seq.mk (List.filter keep (Seq.ante s)) (Seq.succ s)

(** An extern procedure (unknown code) with a contract (an assumption)
    has frames like a declared one, for its contract. *)
let has_contract h = List.exists (fun c -> c.cproc = h) !contracts

(** The frames with known procedure, from the facts @x tar = F (also inside
    conjunctions), and the frames of calls in them. *)
let frame_facts (s : Seq.t) : (st * Program.proc) list =
  let prog = !K.prog in
    FS.fold
      (fun f acc ->
        if is_rigid_sf f then
          List.filter_map
            (function
              | Lab (_, (Cmp (Eq, Num n, LocTar x) | Cmp (Eq, LocTar x, Num n)))
                when Program.declared prog n || has_contract n ->
                  Some (x, Program.find_proc prog n)
              | _ -> None)
            (split_conj f)
          @ acc
        else acc)
      s.ante []
  |> List.sort_uniq compare

(** The lemma => @_y forall[any*] r. @r psi[r/z] of a contract => @z psi
    (psi may mention z, as @z.0 for the
    entry): by forall-R with a fresh _r in _y.any*, whose premise closes by
    the contract with z := _r. Symbolic execution instantiates it at the
    frames of the procedure that it reaches. *)
let star_lemma (c : contract) =
  let name = c.cname ^ "@any*" in
  if Hashtbl.mem proved name then Some name
  else
    match K.find_lemma c.cname with
    | Some l when FS.is_empty l.lseq.ante -> (
        match FS.elements l.lseq.succ with
        | [ (Lab ({ base = SV z; path = [] }, _) as d) ] when z = c.cframe -> (
            let body = match FS.elements (Seq.subst ~st:[ (z, sv "_s") ] (Seq.mk [] [ d ])).succ with [ Lab (_, b) ] -> At (sv "_s", b) | _ -> Tru in
            let goal = K.lab (sv "_y") (AllB (RStar RAny, "_s", body)) in
            let seq = Seq.mk [] [ goal ] in
            match try_ (fun () -> K.binder_r ~fresh:"_r" seq goal) with
            | Some ({ prems = [ (p, _, _) ]; _ } as a) -> (
                match try_ (fun () -> K.lemma_ax p c.cname ~st:[ (z, sv "_r") ] ~lv:[]) with
                | Some ax ->
                    let dd = D.rule seq a [ D.axiom p ax ] in
                    if D.check dd then (register name seq (Cyclic dd) []; Some name) else (tr "star_lemma %s: check fails" c.cname; None)
                | None -> tr "star_lemma %s: not an instance: %s" c.cname (Seq.to_string p); None)
            | _ -> tr "star_lemma %s: forall-R fails" c.cname; None)
        | _ -> None)
    | _ -> None

(** The hypotheses for a leaf, at each frame x the sequent knows (@x &tar ==
    F): the contracts of F at x itself (as cself allows), and those of the
    procedures called inside F as one forall[any*] hypothesis at x each
    ([star_lemma]), which symbolic execution instantiates at their frames
    (Symex.box_instances). *)
let hyp_instances (s : Seq.t) =
  List.concat_map
    (fun (x, (p : Program.proc)) ->
      let inside = Plan.called_inside !K.prog p in
      List.filter_map (fun c -> if c.cproc = p.id && c.cself then Some (c.cname, [ (c.cframe, x) ]) else None) !contracts
      @ List.filter_map (fun c -> if List.mem c.cproc inside then Option.map (fun n -> (n, [ ("_y", x) ])) (star_lemma c) else None) !contracts)
    (frame_facts s)

(** Apply lemmas without antecedent-requirements that add one formula each. *)
let rec add_lemmas (s : Seq.t) (ls : (string * (string * st) list) list) (k : Seq.t -> D.t option) : D.t option =
  match ls with
  | [] -> k s
  | (n, eta) :: rest -> (
      match try_ (fun () -> K.lemma s n ~st:eta ~lv:[]) with
      | Some ({ prems = [ (p, _, _) ]; _ } as a) -> (
          match add_lemmas p rest k with Some d -> Some (D.rule s a [ d ]) | None -> None)
      | Some ({ prems = []; _ } as a) -> Some (D.axiom s a)
      | _ -> add_lemmas s rest k)

(** A hypothesis n[eta] whose lemma is => @z psi, with eta(z) = b.w for a
    state variable b and a word w, but Q(b.w) not in [s]: subst needs
    Q(b.w), which only symbolic execution may show. Instead the derived
    lemma => @_y [w] psi[_y.w/z] (by [w]R, whose premise
    Q(_y.w) => @_y.w psi[_y.w/z] closes by the lemma) is used with
    _y := b; symbolic execution instantiates the box once b.w is known. *)
let boxed_hyp (s : Seq.t) ((n, eta) as h) =
  match K.find_lemma n with
  | Some l when FS.is_empty l.lseq.ante -> (
      match FS.elements l.lseq.succ with
      | [ Lab ({ base = SV z; path = [] }, _) as d ] -> (
          match List.assoc_opt z eta with
          | Some ({ base = SV b; path = w } : st) when w <> [] && not (Seq.hasQ s (st_append (sv b) w)) ->
              let y = "_y" in
              let name = n ^ "@" ^ String.concat "." (List.map string_of_letter w) in
              let ok =
                Hashtbl.mem proved name
                ||
                let yw = st_append (sv y) w in
                let inner = match FS.elements (Seq.subst ~st:[ (z, yw) ] (Seq.mk [] [ d ])).succ with [ Lab (_, psi) ] -> Some psi | _ -> None in
                match inner with
                | None -> false
                | Some psi ->
                    let rel = List.fold_left (fun acc a -> if acc = REps then RLet a else RSeq (acc, RLet a)) REps w in
                    let goal = K.lab (sv y) (Box (rel, psi)) in
                    let seq = Seq.mk [] [ goal ] in
                    match try_ (fun () -> K.binder_r seq goal) with
                    | Some ({ prems = [ (p, _, _) ]; _ } as a) -> (
                        match try_ (fun () -> K.lemma_ax p n ~st:[ (z, yw) ] ~lv:[]) with
                        | Some c ->
                            let dd = D.rule seq a [ D.axiom p c ] in
                            if D.check dd then (register name seq (Cyclic dd) []; true) else false
                        | None -> false)
                    | _ -> false
              in
              if ok then (name, (y, sv b) :: List.remove_assoc z eta) else h
          | _ -> h)
      | _ -> h)
  | _ -> h

(** Close the sequent by a basic dependent assertion: weaken it to the
    relevant formulas (and to [focus] in the succedent), add the
    hypotheses, prove the result by symbolic execution and apply it. *)
let rec by_basic ?focus ?(label = "") ?(with_hyps = true) (s : Seq.t) : D.t option =
  Smt.step ();
  let s1 = match focus with Some fs -> Seq.mk (Seq.ante s) fs | None -> s in
  let s1 = relevant s1 in
  let wk_step k =
    if Seq.equal s1 s then k s
    else match try_ (fun () -> K.wk s s1) with Some a -> Option.map (fun d -> D.rule s a [ d ]) (k s1) | None -> None
  in
  let hyps = if with_hyps then List.map (boxed_hyp s1) (hyp_instances s1) else [] in
  (* a hypothesis Q(x) => @x phi needs Q(x): a frame x whose existence
     only symbolic execution shows (e.g. a call in an iteration of which the
     next one is known) gets Q(x) by a cut, proved as a basic dependent
     assertion (without hypotheses) *)
  let missing_qs (s : Seq.t) =
    List.concat_map
      (fun (n, eta) ->
        match K.find_lemma n with
        | Some l ->
            (* the Q atoms of the lemma, and Q(eta(sigma)) for the state
               terms that are not variables (subst) *)
            let vars = Seq.state_vars l.lseq in
            let subst_qs =
              List.filter_map (fun (x, (t : st)) -> match t with { base = SV _; path = [] } -> None | _ -> if List.mem x vars then Some (mkQ t) else None) eta
            in
            (FS.elements (Seq.subst ~st:eta l.lseq).ante |> List.filter isQ) @ subst_qs
            |> List.filter (fun f -> not (FS.mem f s.ante))
        | None -> [])
      hyps
    |> List.sort_uniq compare
  in
  let rec with_qs qs (s : Seq.t) k =
    match qs with
    | [] -> k s
    | q :: rest -> (
        match cut_with_basic s q with
        | Some (s', wrap) -> Option.map wrap (with_qs rest s' k)
        | None -> with_qs rest s k)
  and cut_with_basic s q =
    match try_ (fun () -> K.cut s q) with
    | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; _ } as a) -> (
        match by_basic ~with_hyps:false ~focus:[ q ] ~label:".state" p1 with
        | Some d1 -> Some (p2, fun d2 -> D.rule s a [ d1; d2 ])
        | None -> None)
    | _ -> None
  in
  if !trace && hyps <> [] then
    tr "hypotheses: %s"
      (String.concat ", " (List.map (fun (n, e) -> n ^ "[" ^ String.concat "," (List.map (fun (x, t) -> x ^ ":=" ^ string_of_st t) e) ^ "]") hyps));
  wk_step (fun s1 ->
      with_qs (missing_qs s1) s1 @@ fun s1 ->
      add_lemmas s1 hyps (fun s2 ->
          let key =
            (match !Symex.no_reentry with [] -> "" | ids -> "[no re-entry " ^ String.concat "," (List.map string_of_int ids) ^ "] ")
            ^ Seq.to_string s2
          in
          let name =
            match Hashtbl.find_opt basic_cache key with
            | Some r -> incr st_basic_hits; r
            | None ->
                tr "basic dependent assertion: %s" key;
                incr st_basic_misses;
                let ek = erase_states key in
                if Hashtbl.mem st_alpha_seen ek then incr st_basic_alpha else Hashtbl.replace st_alpha_seen ek ();
                let t0 = Unix.gettimeofday () in
                let sr = Symex.prove s2 in
                st_symex_time := !st_symex_time +. (Unix.gettimeofday () -. t0);
                if sr = None then incr st_basic_failed;
                let r =
                  match sr with
                  | Some d when D.check d ->
                      incr basic_ctr;
                      let n = Printf.sprintf "%s%s.%d" !prefix_name label !basic_ctr in
                      register n s2 (Basic d) hyps;
                      tr "  proved as %s" n;
                      Some n
                  | _ ->
                      tr "  not proved";
                      None
                in
                Hashtbl.replace basic_cache key r;
                r
          in
          match name with
          | Some n -> ( match try_ (fun () -> K.lemma s2 n ~st:[] ~lv:[]) with Some a when a.prems = [] -> Some (D.axiom s2 a) | _ -> None)
          | None -> None))

(** Apply a lemma under a substitution, adding its hypotheses first. *)
let use_lemma (s : Seq.t) name eta (k : Seq.t list -> D.t list option) : D.t option =
  let l = Hashtbl.find proved name in
  let hyps = List.map (fun (n, e) -> (n, List.map (fun (x, t) -> (x, subst_st_st eta [] t)) e)) l.hyps in
  add_lemmas s hyps (fun s' ->
      match try_ (fun () -> K.lemma s' name ~st:eta ~lv:[]) with
      | Some a -> (
          match k (List.map (fun (p, _, _) -> p) a.prems) with Some ds -> Some (D.rule s' a ds) | None -> None)
      | None -> None)

(* ------------------------------------------------------------------------- *)
(* Small steps                                                               *)
(* ------------------------------------------------------------------------- *)

let close (s : Seq.t) =
  MT.close s |? fun () -> if Seq.rigid s.succ = [] then None else Option.map (D.axiom s) (try_ (fun () -> K.arith s))

(** The rule [a], all its premises proved by [k]. *)
let all (s : Seq.t) a k = MT.rule s a (fun _ -> k)

(** The rule [rule] at [s], if it applies, its premises proved by [k]. *)
let step_by (s : Seq.t) rule k = match try_ (fun () -> rule s) with Some a -> all s a k | None -> None

(** cut F where Gamma => F is closed by [first]. *)
let cut_with (s : Seq.t) f ~first k =
  if FS.mem f s.ante then k s
  else
    let a = K.cut s f in
    match a.prems with
    | [ (p1, _, _); (p2, _, _) ] -> (
        match first p1 with
        | Some d1 -> ( match k p2 with Some d2 -> Some (D.rule s a [ d1; d2 ]) | None -> None)
        | None -> None)
    | _ -> None

(** A rigid consequence F of the rigid formulas, added by cut and arith. *)
let cut_arith (s : Seq.t) f k =
  cut_with s f ~first:(fun p1 -> Option.map (D.axiom p1) (try_ (fun () -> K.arith ~goals:[ (match f with Lab (_, g) -> g | _ -> Tru) ] p1))) k

(* ------------------------------------------------------------------------- *)
(* Decomposition                                                             *)
(* ------------------------------------------------------------------------- *)

(** prefix: Q of the syntactic prefixes and of the sources of memberships. *)
let prefix_step (s : Seq.t) =
  FS.elements s.ante
  |> List.find_map (fun f ->
         match destQ f with
         | Some x -> (
             let syn = match K.split_last x with Some (t, _) when not (Seq.hasQ s t) -> try_ (fun () -> K.prefix s x t) | _ -> None in
             syn
             |? fun () ->
             FS.elements s.ante
             |> List.find_map (function
                  | Mem (a, b, _) when a = x && not (Seq.hasQ s b) -> try_ (fun () -> K.prefix s x b)
                  | _ -> None))
         | None -> None)

(* ------------------------------------------------------------------------- *)
(* Named basic dependent assertions                                          *)
(* ------------------------------------------------------------------------- *)

(** A basic dependent assertion [seq] proved as a lemma, by its name: the
    lemma at the leaf of the derivation of [by_basic] if that is a chain
    (weakened, or with hypotheses), otherwise the derivation itself,
    registered as a lemma. *)
let basic_named seq label =
  match by_basic ~label seq with
  | Some d -> (
      let rec leaf (d : D.t) = match d.step with D.Rule ({ kind = K.Lemma n; _ }, []) -> Some n | D.Rule (_, [ k ]) -> leaf k | _ -> None in
      match leaf d with
      | Some n -> Some n
      | None when D.check d ->
          (* not a chain (e.g. Q(x) cut in for a hypothesis) *)
          incr basic_ctr;
          let n = Printf.sprintf "%s%s.%d" !prefix_name label !basic_ctr in
          register n seq (Basic d) [];
          tr "  proved as %s" n;
          Some n
      | None -> None)
  | None -> None

(* ------------------------------------------------------------------------- *)
(* Assertions by the tableau                                                 *)
(* ------------------------------------------------------------------------- *)

(** The frame of an assertion. *)
let wv = "_w"

(** The antecedent of a contract at x, split into its parts. *)
let rec antecedent x (s : Seq.t) k =
  let part = function
    | Lab (_, And _) as f when is_rigid_sf f -> None
    | Lab (t, And _) as f when t = x -> try_ (fun () -> K.prop_l s f)
    | Lab (t, Dia (RLet (L 0), _)) as f when t = x -> try_ (fun () -> K.binder_l ~fresh:(fresh s "r") s f)
    | _ -> None
  in
  match List.find_map part (Seq.ante s) with Some a -> all s a (fun s -> antecedent x s k) | None -> k s

(** Q(x): by the states below, or else asked. *)
let known_state (x : st) (s : Seq.t) k =
  if Seq.hasQ s x then k s
  else
    match List.find_opt (fun (t : st) -> t.base = x.base && MT.is_prefix x.path t.path) (MT.known s) with
    | Some t -> all s (K.prefix s t x) k
    | None -> cut_with s (mkQ x) ~first:(fun p -> by_basic ~focus:[ mkQ x ] ~label:".state" p) k

(** A question about the program, with the contracts or else without them (they
    hide the body, where the goal may be). *)
let ask_basic (s : Seq.t) = by_basic s |? fun () -> by_basic ~with_hyps:false s

(** [k] proves something by the tableau, with the theory [th]. *)
let tableau th k =
  let saved = !MT.theory in
  MT.trace := !trace;
  (MT.register := fun n d -> register n d.D.seq (Cyclic d) []);
  MT.nodes := [];
  MT.links := [];
  MT.theory := th;
  Fun.protect ~finally:(fun () -> MT.theory := saved) k

(** The assertions proved about the iterations, with their procedure: the
    assumptions of later ones. What holds when a loop returns ([#]p), is
    not one of them, but a contract. *)
let invariants : (string * int * form) list ref = ref []

let rec about_return f =
  let rec ret = function RHash -> true | RSeq (a, b) | RAlt (a, b) -> ret a || ret b | _ -> false in
  match f with
  | Box (r, g) | AllB (r, _, g) | Dia (r, g) | ExB (r, _, g) -> ret r || about_return g
  | Not g | At (_, g) | ExI (_, g) | AllI (_, g) -> about_return g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> about_return a || about_return b
  | _ -> false

(** The body of a formula about iterations, without its modalities; and
    those of all such formulas in f. *)
let rec body_of = function Box (_, g) | AllB (_, _, g) | Dia (_, g) | ExB (_, _, g) | At (_, g) -> body_of g | g -> g

let rec bodies_in f =
  match f with
  | Box (_, g) | AllB (_, _, g) | Dia (_, g) | ExB (_, _, g) -> body_of f :: bodies_in g
  | At (_, g) | Not g | ExI (_, g) | AllI (_, g) -> bodies_in g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> bodies_in a @ bodies_in b
  | _ -> []

(** The invariants of the procedure executed at x, whose antecedent holds
    there, are added. *)
let assume_invariants (x : st) (s : Seq.t) k =
  (* an antecedent: each part is there, or is proved without links *)
  let rec implied (s : Seq.t) =
    close s |? fun () ->
    match FS.elements s.succ with [ (Lab (_, And _) as f) ] -> all s (K.prop_r s f) implied | _ -> by_basic s
  in
  let invariant (s : Seq.t) (n, _, f) =
    match (f, try_ (fun () -> K.lemma s n ~st:[ (wv, x) ] ~lv:[])) with
    | Imp (a, _), Some ({ prems = [ (p, _, _) ]; _ } as lemma) -> (
        match try_ (fun () -> K.imp_l p (lab x f)) with
        | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; _ } as imp) ->
            let q = Seq.mk (Seq.ante s) [ lab x a ] in
            Option.map
              (fun d ->
                let d = if Seq.equal q p1 then d else D.rule p1 (K.wk p1 q) [ d ] in
                let p2' = Seq.rem_ante (lab x f) p2 in
                (p2', fun d2 -> D.rule s lemma [ D.rule p imp [ d; (if Seq.equal p2 p2' then d2 else D.rule p2 (K.wk p2 p2') [ d2 ]) ] ]))
              (implied q)
        | _ -> None)
    | _ -> None
  in
  let rec go ls (s : Seq.t) =
    match ls with
    | [] -> k s
    | l :: ls -> ( match invariant s l with Some (p, wrap) -> Option.map wrap (go ls p) | None -> go ls s)
  in
  go (List.filter (fun (_, g, _) -> K.tar_of s x = Some g) !invariants) s

(** A sequent without iterations is one question. Its propositional structure
    is opened and exists<w> in the succedent gets the state named by w, but
    the other modalities are left to [Symex]. It is asked with the contracts,
    or else without them: a contract hides the body, where the goal may be. *)
let rec question (s : Seq.t) : D.t option =
  let open_ side f =
    match (f, side) with
    | Lab (_, (And _ | Iff _)), `L when not (is_rigid_sf f) -> try_ (fun () -> K.prop_l s f)
    | Lab (_, Imp _), `R when not (is_rigid_sf f) -> try_ (fun () -> K.imp_r s f)
    | Lab (_, (And _ | Iff _ | Or _ | Not _)), `R when not (is_rigid_sf f) -> try_ (fun () -> K.prop_r s f)
    | Lab (_, AllI _), `R when not (is_rigid_sf f) -> try_ (fun () -> K.binder_r ~fresh:(fresh s "k") s f)
    | Lab (t, ExB (r, _, _)), `R when not (isQ f) -> Option.bind (K.word_of r) (fun w -> try_ (fun () -> K.witness_r s f (st_append t w)))
    | _ -> None
  in
  (* the state that exists<w> names *)
  let state = function
    | Lab (t, ExB (r, _, _)) as f when not (isQ f) ->
        Option.bind (K.word_of r) (fun w ->
            let q = mkQ (st_append t w) in
            if FS.mem q s.ante then None else cut_with s q ~first:(fun p -> by_basic ~focus:[ q ] ~label:".state" p) question)
    | _ -> None
  in
  close s |? fun () ->
  match List.find_map (open_ `L) (Seq.ante s) |? fun () -> List.find_map (open_ `R) (Seq.succ s) with
  | Some a -> all s a question
  | None -> List.find_map state (Seq.succ s) |? fun () -> ask_basic s

(* ------------------------------------------------------------------------- *)
(* The program as the theory of the tableau                                  *)
(* ------------------------------------------------------------------------- *)

(* [Modal_tableau] only knows modal logic. What it needs to know about the
   program is chosen here, and each question is a basic dependent assertion:

   - before the step from m: does the goal hold at the next place of z? For z
     in t.r*, this is t. If t is not known either, as it is y.w for a y in
     t'.r'*, it is t'.w. A goal that waits at a state below m is asked with no
     iteration ([r*]p as p): this is the first place. So the goal is the
     invariant at the places where z can be. If there is a loop on the way
     from one to the next, it needs an invariant of its own: an assertion
     proved before, [r]p on the left;
   - which procedure is executed at the next state?
   - exists<w> e on the right: is there a state m.w? It is e then.

   What was proved before about the iterations of a procedure is assumed where
   this procedure is entered. When no goal about iterations is left, the rest
   is one question; this includes what is said of all frames below ([any*]p). *)

(** A formula about iterations; those about all frames below a state (any* )
    are not, they are left to [Symex]. *)
let has_iterations f =
  let rec star = function RStar RAny -> false | RStar _ -> true | RSeq (a, b) | RAlt (a, b) -> star a || star b | _ -> false in
  let rec go = function
    | Dia (r, p) | Box (r, p) | ExB (r, _, p) | AllB (r, _, p) -> star r || go p
    | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> go a || go b
    | Not a | At (_, a) | ExI (_, a) | AllI (_, a) -> go a
    | _ -> false
  in
  go f

(** What is to be proved about z, as a formula of the state t of z; that a
    state z.w exists is an assumption. *)
let goal_about (s : Seq.t) z =
  let about_z f = List.exists (fun (t : st) -> t.base = z.base) (st_occ_sf f) in
  let forms side = List.filter_map (function Lab (t, g) as f when about_z f && f <> mkQ z && not (MT.has_goal side g) -> Some (At (t, g)) | _ -> None) in
  let all op = function [] -> None | f :: fs -> Some (List.fold_left op f fs) in
  match (all (fun a b -> And (a, b)) (forms L (Seq.ante s)), all (fun a b -> Or (a, b)) (forms R (Seq.succ s))) with
  | _, None -> None
  | None, Some g -> Some g
  | Some p, Some g -> Some (Imp (p, g))

(** The goals [r*]p that wait, with no iteration: p. *)
let first_goals (s : Seq.t) m =
  let rec none = function RStar _ -> REps | RSeq (a, b) -> ( match (none a, none b) with REps, r | r, REps -> r | a, b -> RSeq (a, b)) | RAlt (a, b) -> RAlt (none a, none b) | r -> r in
  let rec go = function Box (r, p) -> ( match none r with REps -> go p | r -> Box (r, p)) | p -> p in
  List.filter_map
    (function
      | Lab (t, g) when t <> m && List.mem t (MT.known s) && t.base = m.base && MT.under s m t && MT.has_goal R g ->
          let g = go g in
          if MT.has_goal R g then None else Some (norm_sf (Lab (t, g)))
      | _ -> None)
    (Seq.succ s)

(** The goals at the next places, for z in t.r*. *)
let next_goals (s : Seq.t) =
  let source (x : st) = List.find_map (fun (y, t, r) -> match r with RStar _ when y = x -> Some t | _ -> None) (MT.positions s) in
  let rec place (t : st) = match source { t with path = [] } with Some t' -> place (st_append t' t.path) | None -> t in
  let known = MT.known s in
  (* t.w, if this state exists: t is known *)
  let rec split (t : st) w = if List.mem t known then Some (t, w) else match K.split_last t with Some (t', l) -> split t' (l :: w) | None -> None in
  List.filter_map
    (fun (z, t, r) ->
      match (r, z) with
      | RStar _, { base = SV v; path = [] } ->
          Option.bind (goal_about s z) (fun g ->
              Option.map
                (fun (t, w) ->
                  let at t = subst_form ~st:[ (v, t) ] g in
                  if w = [] then norm_sf (Lab (t, at t))
                  else
                    let x = MT.fresh "n" in
                    let r = List.fold_right (fun l r -> if r = REps then RLet l else RSeq (RLet l, r)) w REps in
                    norm_sf (Lab (t, AllB (r, x, at (sv x)))))
                (split (place t) []))
      | _ -> None)
    (MT.positions s)

(** The theory of the program, for the goal s. *)
let program_theory (s : Seq.t) : MT.theory =
  (* the invariants assumed are not for [Symex], neither as formulas nor as
     contracts: it would use them at all iterations that it can reach. What
     they say of a state, the tableau adds. *)
  let own = List.concat_map (function Lab (_, f) -> bodies_in f | Mem _ -> []) (Seq.succ s) in
  let mine = function Lab (_, g) -> (not (has_iterations g)) || List.exists (fun b -> List.mem b own) (bodies_in g) | Mem _ -> true in
  let is_invariant c = List.exists (fun (n, _, _) -> c.cname = n || c.cname = "call." ^ n) !invariants in
  let asked prove (s : Seq.t) =
    let p = { s with ante = FS.filter mine s.ante } in
    let saved = !contracts in
    contracts := List.filter (fun c -> not (is_invariant c)) saved;
    Fun.protect ~finally:(fun () -> contracts := saved) @@ fun () ->
    if Seq.equal p s then prove s else Option.map (fun d -> D.rule s (K.wk s p) [ d ]) (prove p)
  in
  (* f is added, if it is proved *)
  let ask f (s : Seq.t) k =
    if FS.mem f s.ante then k s
    else
      let q = Seq.mk (Seq.ante s) [ f ] in
      match asked by_basic q with
      | Some d -> tr "  yes: %s" (string_of_sf f); cut_with s f ~first:(fun p -> MT.weaken p q (fun _ -> Some d)) k
      | None -> tr "  no: %s" (string_of_sf f); k s
  in
  let rec ask_all fs s k = match fs with [] -> k s | f :: fs -> ask f s (fun s -> ask_all fs s k) in
  let callee (s : Seq.t) u =
    Option.bind (K.split_last u) (fun (m, a) -> Option.bind (K.cur_proc s m) (fun p -> Option.bind (K.line_of s m a) (K.callee_at p)))
  in
  let add moment (s : Seq.t) k =
    match (moment : MT.moment) with
    | Node _ -> k s
    | Exists f -> ask f s k
    | Leave m -> ask_all (first_goals s m @ next_goals s) s k
    | Enter (m, u) ->
        let procedure = List.map (K.tar_eq u) (Option.to_list (callee s u)) in
        ask_all procedure s (fun s -> if K.tar_of s u <> K.tar_of s m then assume_invariants u s k else k s)
  in
  { owns = (fun f -> not (has_iterations f)); add; check = Some (asked question) }

(** Q(w) => @w phi, with the program. *)
let by_tableau (s : Seq.t) =
  let w = sv wv in
  let prove s = assume_invariants w s (MT.prove w) in
  tableau (program_theory s) @@ fun () ->
  match Seq.succ s with
  | [ (Lab (_, Imp _) as f) ] when MT.goal_left s -> step_by s (fun s -> K.imp_r s f) (fun s -> antecedent w s prove)
  | _ -> MT.prove w s

(** The goal s at w by logic alone, without the program. *)
let by_logic w (s : Seq.t) = tableau MT.no_theory (fun () -> MT.prove w s)

(* ------------------------------------------------------------------------- *)
(* Contracts                                                                 *)
(* ------------------------------------------------------------------------- *)

let uv = "_u"

(** A goal about frames inside a frame [own]: hypotheses R_j of a body
    specification, each by exists-alpha-R with the witness [own].0
    ([Q] of it by a basic dependent assertion, rule frame), [alpha]R with a
    fresh frame sigma and the contract of G_j at sigma (->L); the
    propositional steps between them, and id. A contract is used once at a
    frame, as its consequent stays in the sequent, and not again to prove
    its own antecedent at a frame further inside: that would need the same
    antecedent there, without end ([used]: the contracts with the frame, or
    with none in the proof of their antecedent). *)
let by_contracts ~(own : st) =
  let lemmas_of g = List.filter_map (fun c -> if c.cproc = g then Some c.cname else None) !contracts in
  let rec go used (s : Seq.t) : D.t option =
      Smt.step ();
      close s
      |? (fun () -> Symex.close_goals s)
      |? fun () ->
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
                         match if List.mem (cn, Some x) used || List.mem (cn, None) used then None else try_ (fun () -> K.lemma s cn ~st:[ (wv, x) ] ~lv:[]) with
                         | Some ({ prems = [ (p1, _, _) ]; _ } as a1) -> (
                             match FS.elements (FS.diff p1.ante s.ante) with
                             | [ h ] when FS.mem h s.succ -> Option.map (fun d -> D.rule s a1 [ d ]) (close p1)
                             | [ (Lab (_, Imp _) as h) ] -> (
                                 match try_ (fun () -> K.imp_l p1 h) with
                                 | Some a2 -> Option.map (fun d -> D.rule s a1 [ d ]) (all p1 a2 (fun p -> go ((cn, if FS.equal p.succ p1.succ then Some x else None) :: used) p))
                                 | None -> None)
                             | _ -> None)
                         | _ -> None)
                       (lemmas_of g)
                 | None -> None)
             | _ -> None)
      in
      by_contract ()
      |? fun () ->
      (* the invertible steps *)
      let step =
        FS.elements s.succ
        |> List.find_map (function
             | Lab (_, Imp _) as g -> try_ (fun () -> K.imp_r s g)
             | Lab (_, And _) as g -> try_ (fun () -> K.prop_r s g)
             | Lab (t, ExB (RLet (L 0), _, _)) as g when Seq.hasQ s (t +/ L 0) -> try_ (fun () -> K.witness_r s g (t +/ L 0))
             | Lab (t, ExB (RLet (L 0), _, _)) -> (
                 (* Q(t.0), the witness, by a basic dependent
                    assertion (rule frame) *)
                 match K.tar_of s t with
                 | Some g -> (
                     match basic_named (Seq.mk [ mkQ t; K.tar_eq t g ] [ mkQ (t +/ L 0) ]) ".frame" with
                     | Some n -> try_ (fun () -> K.lemma s n ~st:[] ~lv:[])
                     | None -> None)
                 | None -> None)
             | Lab (_, Box _) as g -> try_ (fun () -> K.binder_r ~fresh:(fresh s "r") s g)
             | _ -> None)
        |> fun o ->
        o
        |? fun () ->
        FS.elements s.ante
        |> List.find_map (function
             | Lab (_, (And _ | Not _)) as g when not (Ast.is_rigid_sf g) -> try_ (fun () -> K.prop_l s g)
             | _ -> None)
      in
      match step with Some a -> all s a (go used) | None -> None
  in
  go


(* The contract of a recursive procedure F (or of one with a body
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
      assumed, and [Symex] executes the body of the call.
   4. The goal at m, with these assumptions, is one question.

   With a body specification of F (as of unknown code),

     A /\ R_1 /\ ... /\ R_k -> psi,   R_j = exists<0> e. [r](&tar == G /\ <0>c -> psi'),

   psi follows from the R_j. For each of them, the next frame y is any one in
   m.r that is a frame of G with c: what c says about t < @e t answers the
   question of 2. *)

type member = {
  p : Program.proc;
  a : form;
  psi : form;
  terms : (term * string) list;  (** with the lemma for t < 0 *)
  variants : (string * int * form) list;
  spec : (string * body_spec) option;  (** the body specification, used as the body *)
}

(** The variant assertions proved, with their procedure. *)
let variants : (string * int * form) list ref = ref []

(** The states that the contracts name from outside (a loop contract: the
    frame where the loop starts); they are the same at all nodes. *)
let fixed : string list ref = ref []
let is_fixed (t : st) = match t.base with SV v -> List.mem v !fixed | Eps -> true

let ext = List.fold_left (fun (x : st) l -> x +/ l)
let contract_of m = Imp (m.a, m.psi)
let not_neg t (x : st) = norm_sf (Lab (eps, le (Num 0) (dist_t (x +/ L 0) t)))
let negative t (x : st) = norm_sf (Lab (eps, lt (dist_t (x +/ L 0) t) (Num 0)))

(** The cases t < 0, by the lemma, and 0 <= t. *)
let rec signs x terms (s : Seq.t) k =
  match terms with
  | [] -> k s
  | (t, base) :: terms ->
      if FS.mem (not_neg t x) s.ante then signs x terms s k
      else
        let either = norm_sf (Lab (eps, Or (lt (dist_t (x +/ L 0) t) (Num 0), le (Num 0) (dist_t (x +/ L 0) t)))) in
        let next (s : Seq.t) = if FS.mem (not_neg t x) s.ante then signs x terms s k else use_lemma s base [ (uv, x) ] (function [] -> Some [] | _ -> None) in
        cut_with s (not_neg t x) ~first:(fun p -> Option.map (D.axiom p) (try_ (fun () -> K.arith ~goals:[ (match not_neg t x with Lab (_, g) -> g | _ -> Tru) ] p))) next
        |? fun () -> cut_arith s either (fun s -> match try_ (fun () -> K.prop_l s either) with Some a -> all s a next | None -> None)

(** What is said on the left of all states in m.r ([r]phi) is brought to
    the state ext x path, but for the formulas [but]. *)
let rec carry ~but (x : st) path (s : Seq.t) k =
  let rec open_ seen (s : Seq.t) =
    let box = function
      | Lab (t, Box (r, _)) as f when t = x && (not (K.is_letter r)) && not (List.mem f seen || List.mem f but) ->
          Option.map (fun (a, _) -> (f, a)) (try_ (fun () -> K.by_letter s f))
      | _ -> None
    in
    match List.find_map box (Seq.ante s) with Some (f, a) -> all s a (open_ (f :: seen)) | None -> use [] s
  and use used (s : Seq.t) =
    match path with
    | [] -> k s
    | l :: path -> (
        let y = x +/ l in
        let here = function
          | Lab (t, Box (r, _)) as f when t = x && K.is_letter r && not (List.mem f used || List.mem f but) -> Option.map (fun a -> (f, a)) (try_ (fun () -> K.witness_l s f y))
          | _ -> None
        in
        match List.find_map here (Seq.ante s) with Some (f, a) -> all s a (use (f :: used)) | None -> carry ~but y path s k)
  in
  open_ [] s

(** Comparisons joined by /\ are split. *)
let rec comparisons old (s : Seq.t) k =
  match List.find_map (function Lab (_, And _) as f when is_rigid_sf f && not (FS.mem f old) -> try_ (fun () -> K.prop_l s f) | _ -> None) (Seq.ante s) with
  | Some a -> all s a (fun s -> comparisons old s k)
  | None -> k s

(** The values of s that are not larger than one of the values [ts]. *)
let smaller ts (s : Seq.t) : MT.smaller =
  let there op t' t = FS.mem (Lab (eps, Cmp (op, t', t))) s.ante in
  List.concat_map
    (fun t ->
      List.filter_map
        (fun t' -> if there Lt t' t then Some (t, t', true) else if t = t' || there Le t' t then Some (t, t', false) else None)
        (MT.values s))
    ts

(** The letter of a call at line i of p: $ for the next iteration. *)
let call_letter (p : Program.proc) i = if Plan.iterates p && i = Program.n_of p - 1 then Dollar else L i

(** The calls of procedures with a contract, through others without one. *)
let calls members (p : Program.proc) =
  let member h = List.find_opt (fun m -> m.p.id = h) members in
  let rec from (p : Program.proc) seen =
    List.concat_map
      (fun (i, h) ->
        let l = call_letter p i in
        match member h with
        | Some m -> [ ([ l ], m) ]
        | None when Program.declared !K.prog h && not (List.mem h seen) -> List.map (fun (path, m) -> (l :: path, m)) (from (Program.find_proc !K.prog h) (h :: seen))
        | None -> [])
      (Plan.call_lines p)
  in
  from p []

(** The parts of A at x. *)
let rec conjs = function And (a, b) -> conjs a @ conjs b | g -> [ g ]
let parts m x = List.map (fun g -> lab x g) (conjs m.a)

(** What is known at a node m about the frame x: A and 0 <= t, without what
    the variants say. *)
let about_frame m (x : st) (s : Seq.t) =
  let parts = parts m x in
  let own (t : st) = is_fixed t || t.base = x.base in
  List.filter
    (fun f ->
      match f with
      | Mem _ -> false
      | Lab (t, _) when not (is_rigid_sf f) -> if isQ f then own t else List.mem f parts
      | _ -> List.for_all own (st_occ_sf f))
    (Seq.ante s)

(** The variants of m are assumed at x: [r](t < t0), t0 the value at x. *)
let assume_variants m x facts (s : Seq.t) k =
  let rec go vs (s : Seq.t) =
    match vs with
    | [] -> k s
    | (n, _, f) :: vs -> (
        let proved =
          match f with
          | Imp (a, b) -> (
              let q = Seq.mk facts [ lab x b ] in
              match try_ (fun () -> K.lemma q n ~st:[ (wv, x) ] ~lv:[]) with
              | Some ({ prems = [ (p, _, _) ]; _ } as l) ->
                  Option.bind (try_ (fun () -> K.imp_l p (lab x f))) (fun i ->
                      all p i (fun p -> close p |? fun () -> by_basic { p with succ = FS.singleton (lab x a) } |> fun d -> Option.bind d (fun d -> MT.weaken p d.D.seq (fun _ -> Some d)))
                      |> Option.map (fun d -> (lab x b, q, D.rule q l [ d ])))
              | _ -> None)
          | _ -> None
        in
        match proved with
        | None -> tr "variant %s: not at %s" n (string_of_st x); go vs s
        | Some (b, q, d) ->
            cut_with s b ~first:(fun p -> MT.weaken p q (fun _ -> Some d)) @@ fun s ->
            let rec open_ f s = match f with
              | Lab (_, And _) -> one_of (K.prop_l s f) s
              | Lab (_, ExB (RLet (L 0), _, _)) -> one_of (K.binder_l ~fresh:(fresh s "r") s f) s
              | _ -> go vs s
            and one_of a s = all s a (fun s' -> match FS.elements (FS.diff s'.ante s.Seq.ante) |> List.filter (fun f -> not (isQ f)) with [ f ] -> open_ f s' | _ -> go vs s')
            in
            open_ b s)
  in
  go m.variants s

(** The goal @x psi by the body specification: [k] proves the goal of each R_j,
    at a frame y of G in x.r. *)
let by_spec name x (s : Seq.t) k =
  let rec premise (s : Seq.t) =
    close s |? fun () ->
    match FS.elements s.succ with
    | [ (Lab (_, And _) as f) ] when not (is_rigid_sf f) -> all s (K.prop_r s f) premise
    | [ (Lab (t, ExB (RLet (L 0), _, _)) as f) ] when t = x && not (isQ f) ->
        known_state (x +/ L 0) s (fun s -> match try_ (fun () -> K.witness_r s f (x +/ L 0)) with Some a -> all s a (fun s -> premise { s with succ = FS.remove f s.succ } |> fun d -> Option.bind d (fun d -> MT.weaken s d.D.seq (fun _ -> Some d))) | None -> None)
    | [ (Lab (t, Box (_, Imp (ga, _))) as f) ] when t = x -> (
        let v = fresh s "y" in
        match (Plan.pre_proc ga, try_ (fun () -> K.binder_r ~fresh:v s f)) with
        | Some g, Some a ->
            let y = sv v in
            all s a @@ fun s ->
            step_by s (fun s -> K.imp_r s (List.find (function Lab (_, Imp _) -> true | _ -> false) (Seq.succ s))) @@ fun s ->
            antecedent y s @@ fun s -> comparisons FS.empty s (k g y)
        | _ -> None)
    | _ -> by_basic s
  in
  use_lemma s name [ (wv, x) ] (function
    | [ p ] -> (
        match FS.elements (FS.diff p.ante s.ante) with
        | [ f ] -> (
            match try_ (fun () -> K.imp_l p f) with
            | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; _ } as a) ->
                let only = { p1 with succ = FS.diff p1.succ s.succ } in
                let only = if FS.is_empty only.succ then p1 else only in
                Option.bind (MT.weaken p1 only premise) (fun d1 ->
                    Option.map (fun d2 -> [ D.rule p a [ d1; d2 ] ]) (close p2 |? fun () -> by_basic p2))
            | _ -> None)
        | _ -> None)
    | _ -> None)

(** 2. to 4. at the node x, a frame of m with A and 0 <= t: the contracts of
    the next calls are assumed, then [k] proves the goal. [prove] proves a
    sequent at a new node, or by a link. *)
let at_node members prove m x (s : Seq.t) k =
  let goal = FS.elements s.succ and here = MT.values s in
  let facts = about_frame m x s in
  (* the contract of m' is assumed at y, if it is proved there *)
  let rec assuming facts path m' y (s : Seq.t) ~yes ~no =
    let contract = lab y (contract_of m') in
    match try_ (fun () -> K.cut s contract) with
    | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; _ } as cut) -> (
        let p = { p1 with succ = FS.singleton contract } in
        match MT.weaken p1 p (next_frame facts path m' y) with
        | Some d -> Option.map (fun d2 -> D.rule s cut [ d; d2 ]) (yes contract p2)
        | None -> tr "no contract at %s of %s" (string_of_st y) m'.p.name; no s)
    | _ -> no s
  (* the contract of m' at the next frame y; path: from x to y, if this is a
     word *)
  and next_frame facts path m' y (s : Seq.t) =
    step_by s (fun s -> K.imp_r s (List.hd (Seq.succ s))) @@ fun s ->
    antecedent y s @@ fun s ->
    known_state y s @@ fun s ->
    known_state (y +/ L 0) s @@ fun s ->
    let compared = if m'.p.id = m.p.id || m.spec <> None || m'.spec <> None then List.filter (fun (t, _) -> List.mem_assoc t m'.terms) m.terms else [] in
    let rec compare_all ts (s : Seq.t) k =
      match ts with
      | [] -> k s
      | (t, _) :: ts ->
          let holds c =
            let f = norm_sf (Lab (eps, c (dist_t (y +/ L 0) t) (dist_t (x +/ L 0) t))) in
            let q = Seq.mk (mkQ (y +/ L 0) :: facts) [ f ] in
            Option.map (fun d -> (f, q, d)) (ask_basic q)
          in
          (match holds lt |? fun () -> holds le with
          | Some (f, q, d) -> cut_with s f ~first:(fun p -> MT.weaken p q (fun _ -> Some d)) (fun s -> compare_all ts s k)
          | None -> compare_all ts s k)
    in
    compare_all compared s @@ fun s ->
    let old = s.ante in
    let carried s k = match path with Some path -> carry ~but:(facts @ parts m' y) x (path @ [ L 0 ]) s k | None -> k s in
    carried s @@ fun s ->
    comparisons old s @@ fun s ->
    signs y m'.terms s @@ fun s ->
    (* what gets smaller is for the links, not for the sequent at y *)
    let below = MT.under s y in
    let comparison = function
      | Lab (_, Cmp (Le, Num 0, _)) -> false
      | f -> is_rigid_sf f && (not (isQ f)) && List.exists below (st_occ_sf f) && List.exists (fun t -> not (is_fixed t || below t)) (st_occ_sf f)
    in
    MT.weaken s { s with ante = FS.filter (fun f -> not (comparison f)) s.ante } (prove y (smaller here s))
  in
  let rec go assumed calls (s : Seq.t) =
    match calls with
    | [] -> MT.weaken s (Seq.mk (facts @ assumed) goal) k
    | (path, m') :: calls ->
        assuming (facts @ assumed) (Some path) m' (ext x path) s ~yes:(fun c -> go (c :: assumed) calls) ~no:(go assumed calls)
  in
  match m.spec with
  | None -> assume_variants m x facts s (go [] (calls members m.p))
  | Some (spec, _) ->
      by_spec spec x s (fun g y (s : Seq.t) ->
          let close_ (s : Seq.t) = by_contracts ~own:x [] s |? fun () -> by_basic s in
          match List.find_opt (fun m' -> m'.p.id = g) members with
          | Some m' -> assuming (Seq.ante s) None m' y s ~yes:(fun _ -> close_) ~no:close_
          | None -> close_ s)

(** The program as the theory of the tableau, for contracts. *)
let contract_theory members : MT.theory =
  let add moment (s : Seq.t) k =
    match (moment : MT.moment) with
    | Node (x, prove) -> at_node members prove (List.find (fun m -> K.tar_of s x = Some m.p.id) members) x s k
    | _ -> k s
  in
  { owns = (fun _ -> true); add; check = Some ask_basic }

(** Q(x) => @x(A -> psi). *)
let prove_contract m x (s : Seq.t) =
  step_by s (fun s -> K.imp_r s (List.hd (Seq.succ s))) @@ fun s ->
  antecedent x s @@ fun s ->
  known_state (x +/ L 0) s @@ fun s -> signs x m.terms s (MT.prove x)

(** The ways from p to the next frame of the procedure [target], read off the
    program: what is repeated in between is a star. [avail]: the procedures
    that they may lead through. *)
let rec ways (p : Program.proc) target avail : rel list =
  let seq a b = if b = REps then a else RSeq (a, b) in
  List.concat_map
    (fun (i, h) ->
      let l = match call_letter p i with L i -> RLet (L i) | _ -> RDollar in
      if h = target then [ l ]
      else if List.mem h avail then
        let q = Program.find_proc !K.prog h and avail = List.filter (( <> ) h) avail in
        let again = match ways q h avail with [] -> None | r :: rs -> Some (RStar (List.fold_left (fun a b -> RAlt (a, b)) r rs)) in
        List.map (fun r -> seq l (match again with Some a -> seq a r | None -> r)) (ways q target avail)
      else [])
    (Plan.call_lines p)

(** The contracts &tar == F /\ ... -> psi of f, joined by /\ or with the same
    psi for several procedures (&tar == F \/ &tar == G -> psi). *)
let contracts_of (f : form) =
  let rec procs = function Or (a, b) -> Option.bind (procs a) (fun x -> Option.map (( @ ) x) (procs b)) | Cmp (Eq, Tar, Num n) | Cmp (Eq, Num n, Tar) -> Some [ n ] | _ -> None in
  let one = function
    | Imp (a, psi) -> (
        let cs = conjs a in
        match List.find_map (function Or _ as g -> Option.map (fun ns -> (g, ns)) (procs g) | _ -> None) cs with
        | Some (g, ns) -> List.map (fun n -> Some (n, conj (Cmp (Eq, Tar, Num n) :: List.filter (( <> ) g) cs), psi)) ns
        | None -> [ Option.map (fun n -> (n, a, psi)) (Plan.pre_proc a) ])
    | _ -> [ None ]
  in
  let all = List.concat_map one (conjs f) in
  let simple (n, a, _) = (Program.declared !K.prog n || List.mem_assoc n !rely_edges) && List.for_all (function Cmp (Eq, (Tar | Num _), (Tar | Num _)) | Dia (RLet (L 0), _) | Box _ -> true | _ -> false) (conjs a) in
  if List.for_all (function Some c -> simple c | None -> false) all then Some (List.map Option.get all) else None

(** The contracts cs at any frame: Q(w) => @w(A -> psi), for each. *)
let prove_recursive name (cs : (int * form * form) list) : (form * D.t) list option =
  let u = sv uv and w = sv wv in
  let add acc t = if List.mem t acc then acc else acc @ [ t ] in
  (* a procedure on a cycle with them that has a body specification gets the
     contract that this gives, as long as none is proved *)
  let reach h = Plan.reachable !K.prog !rely_edges h in
  let specified =
    List.filter_map
      (fun (gname, b) ->
        let h = b.bproc in
        let proved = List.exists (fun c -> c.cproc = h && not c.cself && c.cname <> gname && c.cname <> "call." ^ gname) !contracts in
        if List.exists (fun (n, _, _) -> n = h) cs || proved || not (List.exists (fun (n, _, _) -> List.mem h (reach n) && List.mem n (reach h)) cs) then None
        else Some (h, conj (Cmp (Eq, Tar, Num h) :: (if b.bpre = Tru then [] else [ Dia (RLet (L 0), b.bpre) ])), b.bpsi))
      !bodies_given
  in
  let asserted = List.length cs in
  let cs = cs @ specified in
  fixed := List.concat_map (fun (_, a, psi) -> fst (fv_form a) @ fst (fv_form psi)) cs;
  let group = List.map (fun (n, _, _) -> n) cs in
  let recursive n = List.mem n (Plan.reachable !K.prog !rely_edges n) in
  let member (n, a, psi) =
    let p = Program.find_proc !K.prog n in
    let own = List.filter (fun (_, g, _) -> g = n) !variants in
    let spec = body_given n in
    let on_way h = h = n || ((spec <> None || not (List.mem h group)) && List.mem h (Plan.reachable !K.prog !rely_edges n) && List.mem n (Plan.reachable !K.prog !rely_edges h)) in
    let exits = List.concat_map (fun (q : Program.proc) -> if on_way q.id then Plan.variants q else []) (p :: List.filter (fun (q : Program.proc) -> q.id <> n) !K.prog.procs) in
    let in_spec = match spec with Some (_, b) -> List.concat_map (fun r -> Plan.smaller r.re r.rc) b.brelies | None -> [] in
    let ts = List.fold_left add [] (List.concat_map (fun (_, _, f) -> Plan.variant_terms f) own @ in_spec @ exits) |> List.filter (function Num _ -> false | _ -> true) in
    let s = Seq.mk [ mkQ u; mkQ (u +/ L 0) ] [ lab u (Imp (a, psi)) ] in
    let base t =
      match spec with
      | Some spec ->
          let s = Seq.mk (negative t u :: mkQ u :: mkQ (u +/ L 0) :: []) [ lab u (Imp (a, psi)) ] in
          Option.bind (step_by s (fun s -> K.imp_r s (List.hd (Seq.succ s))) (fun s -> antecedent u s (fun s -> Some (D.open_ s)))) (fun d ->
            match D.open_leaves d with
            | [ s ] -> (
                match by_spec (fst spec) u s (fun _ _ s -> by_basic s) with
                | Some d when D.check d && not (D.uses_program d) ->
                    incr basic_ctr;
                    let l = Printf.sprintf "%s.base.%s.%d" !prefix_name p.name !basic_ctr in
                    register l s (Cyclic d) [];
                    Some (t, l)
                | _ -> None)
            | _ -> None)
      | None ->
      (* no call of the recursion is executed *)
      Symex.no_reentry := List.filter recursive (n :: List.filter on_way (Plan.reachable !K.prog !rely_edges n));
      Fun.protect ~finally:(fun () -> Symex.no_reentry := []) @@ fun () ->
      let found = ref None in
      ignore (step_by s (fun s -> K.imp_r s (List.hd (Seq.succ s))) (fun s -> antecedent u s (fun s ->
        found := basic_named (Seq.add_ante [ negative t u ] s) (".base." ^ p.name); None)));
      Option.map (fun l -> (t, l)) !found
    in
    let terms = List.filter_map base ts in
    tr "recursion %s: %s with terms %s" name p.name (String.concat ", " (List.map (fun (t, _) -> string_of_term t) terms));
    { p; a; psi; terms; variants = own; spec }
  in
  let members = List.map member cs in
  (* the ways through other procedures with a contract: what gets smaller *)
  let with_ways m =
    let inside = List.filter (fun h -> h <> m.p.id && List.mem m.p.id (Plan.reachable !K.prog !rely_edges h)) (Plan.reachable !K.prog !rely_edges m.p.id) in
    let direct = List.filter_map (fun (path, m') -> if m'.p.id = m.p.id then Some (List.fold_right (fun l r -> let l = match l with Dollar -> RDollar | l -> RLet l in if r = REps then l else RSeq (l, r)) path REps) else None) (calls members m.p) in
    let found =
      List.concat_map
        (fun r ->
          List.filter_map
            (fun (t, _) ->
              let claim c = Imp (m.a, ExB (RLet (L 0), "e", Box (RSeq (r, RLet (L 0)), c t (AtT (sv "e", t))))) in
              let prove c =
                let f = claim c in
                let n = Printf.sprintf "way.%s.%s.%s.%s" name m.p.name (string_of_rel r) (string_of_form (c t t)) in
                match by_tableau (Seq.mk [ mkQ w ] [ Lab (w, f) ]) with
                | Some d when D.check d && not (D.uses_program d) -> register n (Seq.mk [ mkQ w ] [ Lab (w, f) ]) (Cyclic d) []; Some (n, m.p.id, f)
                | _ -> None
              in
              prove lt |? fun () -> prove le)
            m.terms)
        (List.filter (fun r -> not (List.mem r direct)) (ways m.p m.p.id inside))
    in
    { m with variants = m.variants @ found }
  in
  let members = List.map with_ways members in
  let rec each = function
    | [] -> Some []
    | m :: ms -> (
        let f = contract_of m in
        match prove_contract m w (Seq.mk [ mkQ w ] [ lab w f ]) with
        | Some d when D.check d && not (D.uses_program d) -> Option.map (fun ds -> (f, d) :: ds) (each ms)
        | _ -> tr "recursion %s: no proof for %s" name m.p.name; None)
  in
  tableau (contract_theory members) (fun () -> each (List.filteri (fun i _ -> i < asserted) members))

(** The budget of an assertion
    (cyclist qda prove --steps, --timeout): steps ([Smt.step]) and seconds. *)
let steps : int option ref = ref None
let timeout : float option ref = ref None

(** Where the proof is, for the report of one that is stopped: the most frames that symbolic
    execution entered again per procedure, the limits hit, and the goal it
    was at. *)
let progress () =
  let entered =
    Hashtbl.fold (fun g (n, loop) acc -> (n, (Program.find_proc !K.prog g).name, loop) :: acc) Symex.entered []
    |> List.sort (fun a b -> compare b a)
    |> List.map (fun (n, name, loop) -> Printf.sprintf "%s %s: entered again %d times" (if loop then "loop" else "recursion") name n)
  in
  let goal =
    match !Symex.current with
    | Some s -> [ "goal: " ^ String.concat ", " (List.map string_of_sf (List.filter (fun f -> not (isQ f)) (FS.elements s.Seq.succ))) ]
    | None -> []
  in
  let hits =
    match List.sort compare (List.of_seq (Hashtbl.to_seq Smt.hits)) with
    | [] -> []
    | l -> [ "limits hit: " ^ String.concat ", " (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n) l) ]
  in
  ("proving: " ^ !Symex.assertion) :: entered @ hits @ goal

(** The procedures called by [p] and those reachable from [fid]
    (Plan.callees, Plan.reachable, with the edges through unknown code). *)
let callees ?repeat (p : Program.proc) = Plan.callees ?repeat !K.prog !rely_edges p

let reachable ?repeat fid = Plan.reachable ?repeat !K.prog !rely_edges fid

let about_iterations = Plan.about_iterations

(** A contract about frames of another procedure below (exists<0> e.
    [alpha](&tar == G -> ...), G not the procedure of the frame): it does
    not summarize the frame and only adds facts, also at a frame of its own
    procedure (as rangeBound in examples/qda/libraries/fold_range.qda). *)
let about_below (f : form) =
  match f with
  | Imp (a, (ExB (RLet (L 0), _, Box (_, Imp (ga, c))) | Box (_, Imp (ga, c)))) -> (
      ignore c;
      match (Plan.pre_proc a, Plan.pre_proc ga) with Some p, Some g -> p <> g | _ -> false)
  | _ -> false

(** f is proved by the recursion rule: its contracts, if one is about a
    recursive procedure and not about its iterations. *)
let is_recursion (f : form) =
  match contracts_of f with
  | Some cs
    when List.exists (fun (n, _, _) -> List.mem n (reachable n) || body_given n <> None) cs
         && not (List.for_all (fun (n, _, psi) -> about_iterations psi && not (List.mem n (reachable ~repeat:false n))) cs) -> Some cs
  | _ -> None

(** f by the recursion rule. *)
let by_recursion name (f : form) (s : Seq.t) =
  Option.bind (is_recursion f) @@ fun cs ->
    Option.bind (prove_recursive name cs) @@ fun ds ->
    match ds with
    | [ (g, d) ] when g = f -> Some d
    | _ ->
        let w = sv wv in
        let rec cut_all (s : Seq.t) = function
          | [] -> by_logic w s
          | (g, d) :: ds -> cut_with s (lab w g) ~first:(fun p -> MT.weaken p d.D.seq (fun _ -> Some d)) (fun s -> cut_all s ds)
        in
        cut_all s ds

(** The contract of a procedure G at the calls of it on the way r from F:
    &tar == F /\ ... -> exists<0> p. [r](&tar == G /\ ... -> psi), which may name
    the values of F at p. It is proved for any frame of G and any state p. *)
let by_inner_contract name (f : form) (s : Seq.t) =
  let rec inner = function ExB (RLet (L 0), _, g) | Box (_, g) -> inner g | g -> g in
  match f with
  | Imp (_, (ExB _ | Box _ as g)) when inner g <> g ->
      let c = inner g in
      Option.bind (is_recursion c) @@ fun cs ->
      Option.bind (prove_recursive name cs) @@ fun ds ->
      (match ds with
       | [ (c', d) ] when c' = c ->
           let w = sv wv in
           let n = "inner." ^ name in
           register n (Seq.mk [ mkQ w ] [ lab w c ]) (Cyclic d) [];
           (* to the frame x of G, with the states the names stand for *)
           let rec go names x g (s : Seq.t) =
             match (g, Seq.succ s) with
             | ExB (RLet (L 0), p, g'), [ f ] ->
                 let e = x +/ L 0 in
                 known_state e s (fun s -> match try_ (fun () -> K.witness_r s f e) with
                   | Some a -> all s a (fun s' -> let s1 = { s' with succ = FS.remove f s'.succ } in MT.weaken s' s1 (go ((p, e) :: names) x g'))
                   | None -> None)
             | Box (r, g'), [ f ] ->
                 let v = fresh s "y" in
                 let y = match K.word_of r with Some u -> st_append x u | None -> sv v in
                 step_by s (fun s -> K.binder_r ~fresh:v s f) (go names y g')
             | _ -> use_lemma s n ((wv, x) :: names) (function [] -> Some [] | [ p ] -> Option.map (fun d -> [ d ]) (close p) | _ -> None)
           in
           step_by s (fun s -> K.imp_r s (List.hd (Seq.succ s))) (go [] w g)
       | _ -> None)
  | _ -> None

(* ------------------------------------------------------------------------- *)
(* The assertions of a file                                                  *)
(* ------------------------------------------------------------------------- *)

(** [=> @x f] from the general lemma [Q(w) => @w f] of [name], where Q(x)
    follows from the antecedent of f (by <0>, Q(x.0), and prefix; or, from
    @x &tar == F, by tar-Q in a basic dependent assertion). *)
let instance_at name (f : form) (x : st) : D.t option =
  let s = Seq.mk [] [ Lab (x, f) ] in
  match f with
  | Imp (_, _) -> (
      match try_ (fun () -> K.imp_r s (List.hd (Seq.succ s))) with
      | None -> None
      | Some app ->
          all s app (fun p ->
              let q = mkQ x in
              cut_with p q
                ~first:(fun p1 ->
                  (* decompose the antecedent until Q(x) *)
                  (* each step decomposes the finite antecedent or adds
                     Q of a prefix: it ends without a bound *)
                  let rec dec p =
                      close p
                      |? (fun () -> match prefix_step p with Some a -> all p a dec | None -> None)
                      |? fun () ->
                      match
                        FS.elements p.ante
                        |> List.find_map (fun g ->
                               if is_rigid_sf g || isQ g then None
                               else
                                 match g with
                                 | Lab (_, (And _ | Or _ | Not _)) -> try_ (fun () -> K.prop_l p g)
                                 | Lab (_, (ExB _ | Dia _)) -> try_ (fun () -> K.binder_l ~fresh:(fresh p "r") p g)
                                 | _ -> None)
                      with
                      | Some a -> all p a dec
                      | None ->
                          (* Q(x) from @x &tar == F needs tar-Q, a program
                             rule: a basic dependent assertion *)
                          by_basic ~label:".state" p
                  in
                  dec p1)
                (fun p2 ->
                  use_lemma p2 name [ (wv, x) ] (function
                    | [ p3 ] -> (
                        let h = lab x f in
                        match try_ (fun () -> K.imp_l p3 h) with
                        | Some a -> all p3 a close |> Option.map (fun d -> [ d ])
                        | None -> None)
                    | [] -> Some []
                    | _ -> None))))
  | _ -> None

(** Proves an assertion f: first for any frame w (Q(w) => @w f), which makes it
    a contract for the calls of its procedure, then for the root (=> @eps f). *)
let prove_assertion name (f : form) : D.t option * D.t option =
  (* a variant assertion is about one iteration or call: no recursion *)
  let variant = Plan.is_variant f in
  (* it only adds facts at a frame of its procedure, as what is said of the frames below *)
  let facts_only = about_below f || (variant && not (about_iterations f)) in
  prefix_name := "basic." ^ name;
  let w = sv wv in
  let s = Seq.mk [ mkQ w ] [ Lab (w, f) ] in
  let general =
    match
      (* a variant assertion is about one iteration or call: no recursion *)
      by_logic w s |? fun () ->
      if !K.prog.procs = [] && !K.prog.externs = [] then None
      else if variant then by_tableau s
      else by_inner_contract name f s |? (fun () -> by_recursion name f s) |? (fun () -> by_tableau s)
    with
    | Some d when D.check d && not (D.uses_program d) ->
        register name s (Cyclic d) [];
        (match body_spec_of f with Some b -> bodies_given := !bodies_given @ [ (name, b) ] | None -> ());
        (match f with Imp (a, _) when variant -> Option.iter (fun g -> variants := !variants @ [ (name, g, f) ]) (Plan.pre_proc a) | _ -> ());
        (match f with Imp (a, psi) when about_iterations psi && not (about_return psi) -> Option.iter (fun g -> invariants := !invariants @ [ (name, g, f) ]) (Plan.pre_proc a) | _ -> ());
        (match f with
        | Imp (a, _) -> (
            match Plan.pre_proc a with
            | Some fid -> (
                (* the contract => @w f, usable at frames not known to be reached *)
                match instance_at name f (sv wv) with
                | Some d when D.check d && not (D.uses_program d) ->
                    let cn = "call." ^ name in
                    register cn (Seq.mk [] [ Lab (sv wv, f) ]) (Cyclic d) [];
                    contracts := !contracts @ [ { cname = cn; cproc = fid; cframe = wv; cself = facts_only } ]
                | _ -> contracts := !contracts @ [ { cname = name; cproc = fid; cframe = wv; cself = facts_only } ])
            | None -> ())
        | _ -> ());
        Some d
    | _ -> None
  in
  (* the start state: => @eps f, as Q(eps) holds (root) *)
  let root =
    Option.bind general (fun _ ->
        let r = Seq.mk [] [ Lab (eps, f) ] in
        Option.bind (try_ (fun () -> K.root r)) (fun a -> all r a (fun p -> use_lemma p name [ (wv, eps) ] (function [] -> Some [] | _ -> None))))
  in
  (match root with Some d -> register (name ^ ".root") (Seq.mk [] [ Lab (eps, f) ]) (Cyclic d) [] | None -> ());
  (general, root)

(** An assumption of the input (assume name: phi): registered without proof
    as the lemma Q(w) => @w phi, and, if phi is about a procedure (&tar == F
    ... -> ...), offered as a contract at the frames of F, like a proved
    assertion. Typically the contract of an extern procedure (unknown code). *)
let assume_assertion name (f : form) =
  let w = sv wv in
  register name (Seq.mk [ mkQ w ] [ Lab (w, f) ]) Assumed [];
  (match body_spec_of f with Some b -> bodies_given := !bodies_given @ [ (name, b) ] | None -> ());
  match f with
  | Imp (a, _) -> (
      match Plan.pre_proc a with
      | Some fid ->
          (* as for a proved assertion, the contract => @w phi (without
             Q(w)), usable at frames not known to be reached *)
          let cname =
            match instance_at name f (sv wv) with
            | Some d when D.check d && not (D.uses_program d) ->
                let cn = "call." ^ name in
                register cn (Seq.mk [] [ Lab (sv wv, f) ]) (Cyclic d) [];
                cn
            | _ -> name
          in
          contracts := !contracts @ [ { cname; cproc = fid; cframe = wv; cself = about_below f } ]
      | None -> ())
  | _ -> ()

(** The result of an assertion. *)
type outcome = Proved of D.t | Failed | Timed_out of string list  (** where it was stopped *)


(** What an assertion cost: its time, steps and solver units, and the
    limits it hit (option, times). *)
type cost = { time : float; steps : int; rlimit : int; hit : (string * int) list }

(** The assertions are proved in the order of the file: each may use those
    before it. [report] gets each with its outcome (the derivation for the
    root, if proved). *)
let run (goals : Parse.goal list) ~(report : Parse.goal -> outcome -> cost -> unit) =
  let measure name f =
    Hashtbl.reset Smt.hits;
    Hashtbl.reset Symex.entered;
    Symex.assertion := name;
    Symex.current := None;
    let t0 = Unix.gettimeofday () and s0 = !Smt.steps_count and r0 = !Smt.rlimit_used in
    let x = f () in
    (x, { time = Unix.gettimeofday () -. t0; steps = !Smt.steps_count - s0; rlimit = !Smt.rlimit_used - r0; hit = List.of_seq (Hashtbl.to_seq Smt.hits) })
  in
  (* the call graph through unknown code, from the body specifications *)
  rely_edges := Plan.rely_edges !K.prog goals;
  let assumed, goals = List.partition (fun (g : Parse.goal) -> g.gassume) goals in
  List.iter (fun (g : Parse.goal) -> assume_assertion g.gname g.gform) assumed;
  List.iter
    (fun (g : Parse.goal) ->
      let outcome, c =
        measure g.gname (fun () ->
            match Smt.with_budget ?secs:!timeout !steps (fun () -> snd (prove_assertion g.gname g.gform)) with
            | Some d -> Proved d
            | None -> Failed
            | exception Smt.Timeout -> Timed_out (progress ()))
      in
      report g outcome c)
    goals

(** The lemmas a derivation depends on, transitively, each before the
    derivations that use it. *)
let dependencies (d : D.t) : lemma list =
  let seen = Hashtbl.create 16 and out = ref [] in
  let rec visit d =
    List.iter
      (fun n ->
        if not (Hashtbl.mem seen n) then (
          Hashtbl.replace seen n ();
          match Hashtbl.find_opt proved n with
          | Some l ->
              (match l.origin with Basic d' | Cyclic d' -> visit d' | Assumed -> ());
              out := l :: !out
          | None -> ()))
      (D.lemmas_used d)
  in
  visit d;
  List.rev !out
