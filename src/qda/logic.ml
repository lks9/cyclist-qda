(* The cyclic prover: derives the assertions from basic dependent
   assertions, independently of the program.

   A derivation built here contains only logical rules and lemma
   applications ([Kernel.Logical], [Kernel.Lemma]); it never applies a
   program rule (Fig. 4 of [1]). Whatever depends on the program is a
   basic dependent assertion: a leaf of the search, weakened to the
   formulas that matter, with the contracts of the callees as hypotheses,
   proved by [Symex] without back-links. It is registered as a lemma and
   closes the leaf by a lemma application. All cycles are here.

   The search decomposes the goal with the invertible logical rules, uses
   the loop lemmas of the records of [Plan] for memberships in iteration
   regions (tau' in tau.$* ), and closes the remaining leaves by basic
   dependent assertions. For every record there are two loop lemmas, each
   with a cyclic proof:

   - the invariant (induction over the iterations, Lemma 8.1 of [1])
       Q(x), x in m.$*, X(m)  =>  X(x)
     from the basic dependent assertion (one iteration)
       Q(m.$), X(m)  =>  X(m.$);

   - the loop contract
       =>  @z(&tar == G /\ <0>chi -> <#>R)
     by the recursion scheme (Thm. 8.2 of [1], [prove_recursive_terms]),
     from the basic dependent assertions base case (B), comparison (C) and
     body (D) of one frame and a cycle whose threads are the candidate
     variants (Fig. 6 of [1] for INSERT),

   where X(x) := @x(tar = G /\ @x.0 chi), G the procedure with the loop
   (the iterations x are frames of G, doc/calculus.md, "repeat").

   The loop contracts are the hypotheses of the basic dependent assertions
   at the calls of the loop procedures.

   References [n] are those of src/qda/README.md. *)

open Ast
module K = Derived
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

(** Lemmas that give hypotheses: the loop contracts, with the frame variable
    and the procedure. *)
type contract = {
  cname : string;
  cproc : int;
  cframe : string;
  cparams : string list;
  cshapes : (string * (int * letter)) list;  (** see Plan.record *)
  cself : [ `No | `Always | `Ending ];
      (** also at the frames of the procedure itself: always (variant
          assertions, which only add facts), or only where the sequent is
          about how the frame ends (loop contracts, which summarise it) *)
}

(** The variant assertions of the input: procedure and variant. *)
let hints : (int * term) list ref = ref []

(** Body specifications: an assertion or assumption
      &tar == F /\ <0>pre /\ R_1 /\ ... /\ R_k -> psi,
      R_j = exists<0> e. [any*](&tar == G_j /\ <0>c_j -> psi_j)
    is the body (D) of the recursion scheme for F (Sect. 8.2 of [1]) with
    hypotheses at the frames inside: a frame of F keeps the contract
    &tar == F /\ <0>pre -> psi if every frame of G_j inside it that c_j
    admits (c_j is about the entry e of the frame of F) keeps its own. For
    unknown code (extern F) it is all that is known of the body; F may then
    call G_j back. *)
type rely = { rg : int; re : string; rr : rel; rga : form; rc : form; rpsi : form }

type body_spec = { bproc : int; bform : form; bpre : form; bpsi : form; brelies : rely list }

let body_spec_of (f : form) : body_spec option =
  match f with
  | Imp (a, psi) -> (
      let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
      let plain = function Dia (RLet (L 0), _) | Cmp (Eq, (Tar | Num _), (Tar | Num _)) -> true | _ -> false in
      (* R_j over all frames below (any* ), or, for a procedure without a
         body (unknown code), over its calls of G_j by a path (as
         [1.$*.1], examples/qda/libraries/fold_range.qda) *)
      let unknown = match Plan.pre_proc a with Some fid -> not (Program.declared !K.prog fid) | None -> false in
      let rely = function
        | ExB (RLet (L 0), e, Box (r, Imp (ga, rpsi))) when r = RStar RAny || unknown -> (
            match Plan.pre_proc ga with
            | Some g when List.for_all plain (conjs ga) ->
                let cs = List.filter_map (function Dia (RLet (L 0), c) -> Some c | _ -> None) (conjs ga) in
                Some { rg = g; re = e; rr = r; rga = ga; rc = conj cs; rpsi }
            | _ -> None)
        | Box (r, Imp (ga, rpsi)) when r <> RStar RAny && unknown -> (
            match Plan.pre_proc ga with
            | Some g when List.for_all plain (conjs ga) ->
                let cs = List.filter_map (function Dia (RLet (L 0), c) -> Some c | _ -> None) (conjs ga) in
                Some { rg = g; re = "_no_entry"; rr = r; rga = ga; rc = conj cs; rpsi }
            | _ -> None)
        | _ -> None
      in
      let cs = conjs a in
      let relies = List.filter_map rely cs in
      let pres = List.filter_map (function Dia (RLet (L 0), b) -> Some b | _ -> None) cs in
      match Plan.pre_proc a with
      | Some fid when relies <> [] && List.for_all (fun c -> plain c || rely c <> None) cs ->
          Some { bproc = fid; bform = f; bpre = conj pres; bpsi = psi; brelies = relies }
      | _ -> None)
  | _ -> None

(** The procedures that the body specifications of the input let their
    procedure call (the edges of the call graph through unknown code),
    known before the proofs. *)
let rely_edges : (int * int) list ref = ref []

(** The body specifications proved or assumed so far, with their lemmas
    Q(w) => @w phi. *)
let bodies_given : (string * body_spec) list ref = ref []

let body_given id = List.find_opt (fun (_, b) -> b.bproc = id) !bodies_given

let contracts : contract list ref = ref []

(** The most instances of the parameters of a contract offered at a frame
    (cyclist qda prove --contract-instances). *)
let assignments_default = 8
let max_assignments = ref assignments_default


(** The assertions of the input (for the groups of mutual recursion). *)
let all_goals : Parse.goal list ref = ref []

(** The assumptions of the input (also those read by assume_file). *)
let assumed_goals : Parse.goal list ref = ref []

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
let st_searches : (string * float * (int * int * float) list * bool) list ref = ref []
(* what, time, (depth, nodes, time) per round of the iterative deepening, proved *)
let st_rounds : (int * int * float) list ref = ref []
let st_search_what = ref ""
let st_search_start = ref None  (* the search in progress: start time and node counter *)

let erase_states (s : string) =
  (* the sequent text with the names of state variables (_x, _x0, r12, ...) erased *)
  Str.global_replace (Str.regexp "\\(_[a-z][a-z0-9]*\\|\\br[0-9]+\\)") "_" s
let prefix_name = ref "basic"

(** The formulas that matter for the succedent: rigid formulas,
    hypotheses, labelled formulas, and Q(x) and the memberships (but those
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
  let targets = Symex.goal_states s in
  (* within two letters of a common prefix with a target *)
  let near (t : st) =
    List.exists
      (fun (g : st) ->
        t.base = g.base
        &&
        let rec lcp a b = match (a, b) with x :: a', y :: b' when x = y -> 1 + lcp a' b' | _ -> 0 in
        List.length t.path - lcp t.path g.path <= 2)
      targets
  in
  let keep f =
    match f with
    (* a state x in t.(any* ) of a goal: the frames below t, split by
       Symex (doc/strategy.md, "Frames below a frame") *)
    | Mem (t1, t2, r) when t1.path = [] && (match r with RStar _ | RSeq _ -> true | _ -> false)
                           && FS.exists (fun g -> List.exists (fun (x : st) -> x.base = t1.base) (st_occ_sf g)) s.succ ->
        List.mem t2.base bases
    | Mem (t1, t2, r) -> (match r with RStar _ -> false | _ -> List.mem t1.base bases && List.mem t2.base bases)
    (* a return state t'.# is kept as a state variable is *)
    | _ when isQ f -> (
        match destQ f with
        | Some t -> List.mem t.base bases && (t.path = [] || near t || K.frame_of_return t <> None)
        | None -> false)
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

let frames (s : Seq.t) : (st * Program.proc) list =
  let prog = !K.prog in
  let facts = frame_facts s in
  (* a procedure that reaches itself by calls (a loop or a recursion): its
     frames are summarised by its contracts, the frames inside are not
     looked into *)
  let recursive (q : Program.proc) =
    let rec go seen = function
      | [] -> false
      | (h : Program.proc) :: rest ->
          let cs = List.filter_map (fun i -> Plan.callee prog h i) (List.init (Program.n_of h) Fun.id) in
          if List.exists (fun (c : Program.proc) -> c.id = q.id) cs then true
          else
            let cs = List.filter (fun (c : Program.proc) -> not (List.mem c.id seen)) cs in
            go (List.map (fun (c : Program.proc) -> c.id) cs @ seen) (cs @ rest)
    in
    Plan.loops q || go [ q.id ] [ q ]
  in
  (* the frames of the calls below, through procedures without recursion:
     the call graph without them is acyclic, so this ends *)
  let rec calls (x, p) =
      List.concat_map
           (fun i ->
             let callee =
               match Plan.callee_id p i with
               | Some h when (not (Program.declared prog h)) && has_contract h -> Some (Program.find_proc prog h)
               | _ -> Plan.callee prog p i
             in
             match callee with
             | Some q when Program.n_of q = 0 -> [ (x +/ L i, q) ]
             | Some q when not (recursive q) -> (x +/ L i, q) :: calls (x +/ L i, q)
             | Some q -> [ (x +/ L i, q) ]
             | None -> [])
           (List.init (Program.n_of p) Fun.id)
  in
  List.sort_uniq compare (List.concat_map calls facts)

(** Instantiations of the parameters of a lemma: the free state variables
    of the sequent, the entries (states tau.0) the succedent refers to, and
    the entries of the frames with a known procedure (a parameter the
    succedent does not mention still needs a value); and the frames with a
    known procedure, for the parameters with a shape. *)
let param_candidates (s : Seq.t) =
  let is_entry (t : st) = match List.rev t.path with L 0 :: _ -> true | _ -> false in
  let entries = FS.fold (fun f acc -> st_occ_sf f @ acc) s.succ [] |> List.filter is_entry in
  let entries =
    entries
    @ FS.fold
        (fun f acc ->
          if is_rigid_sf f then
            List.filter_map
              (function Lab (_, (Cmp (Eq, Num _, LocTar x) | Cmp (Eq, LocTar x, Num _))) -> Some (x +/ L 0) | _ -> None)
              (split_conj f)
            @ acc
          else acc)
        s.ante []
  in
  (Seq.state_vars s, List.sort_uniq compare entries, frame_facts s)

(** A parameter whose name is free in the sequent stands for itself (the
    lemmas of one assertion share its names). A parameter with a shape
    (procedure G, letter a: the binder named the state a of a frame of G)
    gets the states tau.a of the frames tau of G; only these can be
    useful values (an instance is sound for any value, so this only
    prunes). Otherwise, or if there is no such frame, any candidate. *)
let rec assignments ?(shapes = []) params ((free, cands, frames) as c) =
  match params with
  | [] -> [ [] ]
  | p :: ps ->
      let shaped () =
        match List.assoc_opt p shapes with
        | Some (g, a) -> List.filter_map (fun (tau, (q : Program.proc)) -> if q.id = g then Some (tau +/ a) else None) frames
        | None -> []
      in
      let cs = if List.mem p free then [ sv p ] else match shaped () with [] -> cands | xs -> List.sort_uniq compare xs in
      List.concat_map (fun x -> List.map (fun a -> (p, x) :: a) (assignments ~shapes ps c)) cs

(** The antecedent of the contract c says something about the entry of its
    frame: <0>P with P not TRUE. *)
let about_entry (c : contract) =
  let rec entry = function
    | Dia (RLet (L 0), b) | ExB (RLet (L 0), _, b) -> b <> Tru
    | And (x, y) -> entry x || entry y
    | _ -> false
  in
  match K.find_lemma c.cname with
  | Some l -> (
      match FS.elements l.lseq.succ with
      | [ Lab (_, Imp (a, _)) ] -> entry a
      | [ Lab (_, Box (_, Imp (a, _))) ] -> entry a
      | _ -> false)
  | None -> false

(** The hypotheses for a leaf: instances of the loop contracts at the
    frames of the loop procedures. *)
let hyp_instances (s : Seq.t) =
  let cands = param_candidates s in
  let own = frame_facts s in
  let goals = Symex.goal_states s in
  (* a goal state g below a state variable v with v in t.alpha (alpha not
     #): if alpha is a known word w, the state t.w with the path of g;
     otherwise it is somewhere inside the frame t, here t.0 *)
  let via_mem exact =
    List.concat_map
      (fun (g : st) ->
        FS.fold
          (fun f acc ->
            match f with
            | Mem ({ base; path = [] }, t, r) when base = g.base && r <> RHash -> (
                match Symex.cword s t r with
                | Some w -> st_append (st_append t w) g.path :: acc
                | None -> if exact then acc else (t +/ L 0) :: acc)
            | _ -> acc)
          s.ante [])
      goals
  in
  (* a goal in a next iteration m.$ (the iteration of an invariant), with
     $ as n_F - 1 if the procedure of m is known *)
  let next_iter (g : st) =
    if not (List.mem Dollar g.path) then None
    else
      Some
        (List.fold_left
           (fun (t : st) a -> match a with Dollar -> (match Symex.cword s t RDollar with Some w -> st_append t w | None -> t +/ a) | _ -> t +/ a)
           { g with path = [] } g.path)
  in
  (* the goals at a state named by a membership or in a next iteration: a
     contract at the frame whose entry is such a goal is not offered
     (below) *)
  let entry_goals = via_mem true @ List.filter_map next_iter goals in
  let goals = goals @ via_mem false @ List.filter_map next_iter goals in
  (* the sequent is about how x ends: no goal state strictly inside x but x.# *)
  let ending x = not (List.exists (fun g -> Symex.is_prefix x g && g <> x && g <> x +/ Hash) goals) in
  let self_ok c x = match c.cself with `No -> false | `Always -> true | `Ending -> ending x in
  List.map (fun f -> (false, f)) (frames s) @ List.map (fun f -> (true, f)) own
  |> List.concat_map (fun (self, (x, (p : Program.proc))) ->
         (* a contract at a frame x whose antecedent is about the entry x.0
            (<0>P) is not offered where x.0 is such a goal: it would need it *)
         List.filter (fun c -> c.cproc = p.id && if self then self_ok c x else not (List.mem (x +/ L 0) entry_goals && about_entry c)) !contracts
         |> List.concat_map (fun c ->
                let asg = assignments ~shapes:c.cshapes c.cparams cands in
                let asg = if List.length asg > !max_assignments then (Smt.hit "--contract-instances"; List.filteri (fun i _ -> i < !max_assignments) asg) else asg in
                List.map (fun a -> (c.cname, (c.cframe, x) :: a)) asg))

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

(** Contracts inside a loop or recursion without a contract: such a frame
    x is executed (unrolled), and the procedures called in it have no
    frames known in advance. A contract => @z psi of such a procedure (no
    other parameters) is offered as => @_y [any*] psi[r/z] with _y := x
    (by [alpha]R with a fresh r in _y.any*, whose premise closes by the
    contract with z := r); symbolic execution instantiates it at the frames
    of the procedure that it reaches ([3, TASE], (3): [any*] before the
    contract of print). *)
let star_hyps (s : Seq.t) =
  let prog = !K.prog in
  let callees (p : Program.proc) = List.filter_map (fun i -> Plan.callee_id p i) (List.init (Program.n_of p) Fun.id) in
  (* the procedures called inside p, transitively *)
  let inside (p : Program.proc) =
    let rec go seen = function
      | [] -> seen
      | h :: rest when List.mem h seen -> go seen rest
      | h :: rest -> go (h :: seen) ((if Program.declared prog h then callees (Program.find_proc prog h) else []) @ rest)
    in
    go [] (callees p)
  in
  let looping (p : Program.proc) = List.mem p.id (inside p) in
  frames s
  |> List.filter (fun (_, (p : Program.proc)) -> looping p && not (has_contract p.id))
  |> List.concat_map (fun (x, (p : Program.proc)) ->
         List.filter (fun c -> c.cparams = [] && c.cproc <> p.id && List.mem c.cproc (inside p)) !contracts
         |> List.filter_map (fun c ->
                match K.find_lemma c.cname with
                | Some l when FS.is_empty l.lseq.ante -> (
                    match FS.elements l.lseq.succ with
                    | [ Lab ({ base = SV z; path = [] }, psi) ] when z = c.cframe ->
                        let name = c.cname ^ "@any*" in
                        let ok =
                          Hashtbl.mem proved name
                          ||
                          let goal = K.lab (sv "_y") (Box (RStar RAny, psi)) in
                          let seq = Seq.mk [] [ goal ] in
                          match try_ (fun () -> K.binder_r ~fresh:"_r" seq goal) with
                          | Some ({ prems = [ (p, _, _) ]; _ } as a) -> (
                              match try_ (fun () -> K.lemma_ax p c.cname ~st:[ (z, sv "_r") ] ~lv:[]) with
                              | Some ax ->
                                  let dd = D.rule seq a [ D.axiom p ax ] in
                                  if D.check dd then (register name seq (Cyclic dd) []; true) else false
                              | None -> false)
                          | _ -> false
                        in
                        if ok then Some (name, [ ("_y", x) ]) else None
                    | _ -> None)
                | _ -> None))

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
  let hyps = if with_hyps then List.map (boxed_hyp s1) (hyp_instances s1) @ star_hyps s1 else [] in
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
          let key = Seq.to_string s2 in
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
  match try_ (fun () -> K.id s) with
  | Some a -> Some (D.axiom s a)
  | None -> (
      match try_ (fun () -> K.mem_ax s) with
      | Some a -> Some (D.axiom s a)
      | None ->
          let goals = Seq.rigid s.succ in
          if goals = [] then None else Option.map (D.axiom s) (try_ (fun () -> K.arith s)))

let one (s : Seq.t) a k = match a.K.prems with [ (p, _, _) ] -> Option.map (fun d -> D.rule s a [ d ]) (k p) | _ -> None

(** The rule [rule] at [s], if it applies, with its one premise continued
    by [k]. *)
let step_by (s : Seq.t) rule k = match try_ (fun () -> rule s) with Some a -> one s a k | None -> None

let all (s : Seq.t) a k =
  let ds = List.map (fun (p, _, _) -> k p) a.K.prems in
  if List.for_all Option.is_some ds then Some (D.rule s a (List.map Option.get ds)) else None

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

(** A relation that ends with any* (all frames below some states). *)
let rec below_all = function RStar RAny -> true | RSeq (_, b) -> below_all b | _ -> false

(** The contracts of the recursion being searched for: a goal [any*] psi
    among them stays whole (doc/strategy.md, "Frames below a frame"). *)
let whole : form list ref = ref []

(** One invertible step, without branching on rigid formulas. *)
let invertible (s : Seq.t) : K.app option =
  Smt.step ();
  let ante =
    FS.elements s.ante
    |> List.find_map (fun f ->
           if is_rigid_sf f then None
           else
             match f with
             | Lab (_, (And _ | Not _ | Iff _ | Or _)) -> try_ (fun () -> K.prop_l s f)
             | Lab (_, Nom _) -> try_ (fun () -> K.nom s f)
             | Lab (_, ExB (REps, _, Tru)) -> None
             | Lab (_, (ExB _ | Dia _)) -> try_ (fun () -> K.binder_l ~fresh:(fresh s "r") s f)
             | Lab (_, ExI _) -> try_ (fun () -> K.binder_l ~fresh:(fresh s "k") s f)
             (* the frame sigma of a hypothesis R_j by a path stays a
                member of it: a frame of the group (rely_frames) *)
             | Mem (_, _, r) when List.exists (fun (_, b) -> List.exists (fun rl -> rl.rr = r && r <> RStar RAny) b.brelies) !bodies_given -> None
             | Mem (_, _, (RSeq _ | RLet _ | RAlt _)) -> try_ (fun () -> K.mem_l ~fresh:(fresh s "r") s f)
             (* a return state kappa in rho.# or a next iteration y in s.$:
                kappa is rho.#, y is s.$ (in-o-L, then in-eps-L) *)
             | Mem ({ base = SV _; path = [] }, _, (RHash | RDollar)) -> try_ (fun () -> K.mem_o_l s f)
             (* the equation x in t.eps after in-eps-L has replaced x
                everywhere else: it says nothing more (wk) *)
             | Mem ({ base = SV v; path = [] }, _, REps) when not (List.mem v (Seq.state_vars (Seq.rem_ante f s))) ->
                 try_ (fun () -> K.wk s (Seq.rem_ante f s))
             | Mem ({ base = SV _; path = [] }, _, REps) | Mem (_, { base = SV _; path = [] }, REps) -> try_ (fun () -> K.rep s f)
             | _ -> None)
  in
  ante
  |? fun () ->
  FS.elements s.succ
  |> List.find_map (fun f ->
         if is_rigid_sf f then None
         else
           match f with
           | Lab (_, Imp _) -> try_ (fun () -> K.imp_r s f)
           | Lab (_, (Or _ | Not _ | And _ | Iff _)) -> try_ (fun () -> K.prop_r s f)
           | Lab (_, Nom _) -> try_ (fun () -> K.nom s f)
           (* a goal about all frames below stays whole: it is a contract
              (the body and the hypotheses at the calls are about it), and
              symbolic execution splits it (doc/strategy.md, "Frames below
              a frame") *)
           | Lab (_, ((Box (r, _) | AllB (r, _, _)) as g)) when below_all r && (r <> RStar RAny || List.mem (canon_f g) !whole) -> None
           (* the same box at a frame above in the antecedent: Symex
              derives it from there (a hypothesis about the frames below) *)
           | Lab (y, Box (_, phi)) when FS.exists (function Lab (w, Box (_, phi')) -> phi' = phi && w <> y | _ -> false) s.ante -> None
           | Lab (_, (Box _ | AllB _)) -> try_ (fun () -> K.binder_r ~fresh:(fresh s "r") s f)
           | Lab (_, AllI _) -> try_ (fun () -> K.binder_r ~fresh:(fresh s "k") s f)
           | _ -> None)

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
(* Records and loop lemmas                                                   *)
(* ------------------------------------------------------------------------- *)

type loop = { r : Plan.record; inv_lemma : string option }

let loops : loop list ref = ref []

let xv = "_x" and mv = "_m"
let stv x path = { base = SV x; path }
let z = stv Plan.zv []

(** chi with the frame z. *)
let chi_at (r : Plan.record) zst = subst_form ~st:[ (Plan.zv, zst) ] r.chi

(** @tau phi in normal form. *)
let at tau f = norm_sf (Lab (tau, f))

(** X(x) = @x(tar = G /\ @x.0 chi) for the iteration x, chi with the frame
    z: a rigid formula. *)
let chi_x (r : Plan.record) zst x =
  (* X(x): at the entry x.0 of an iteration, or at its frame x (Lemma 8.1
     with chi := tar = G /\ psi) *)
  (* with the hypotheses about the frames below x (Plan.record.hyps) *)
  let tar_h = conj (Cmp (Eq, Tar, Num r.g.id) :: List.map (subst_form ~st:[ (Plan.zv, zst) ]) r.hyps) in
  if r.frame then at x (And (tar_h, chi_at r zst))
  else at x (And (tar_h, At (x +/ L 0, chi_at r zst)))

(* ------------------------------------------------------------------------- *)
(* The search                                                                *)
(* ------------------------------------------------------------------------- *)

let max_depth = ref 60

(* the sequents (up to the names of the state variables the search
   introduces, with the hypotheses known) on which [search] failed, with
   the largest depth: a search at a smaller depth fails too *)
let search_failed : (string, int) Hashtbl.t = Hashtbl.create 64

let rec search depth (used : st list) (s : Seq.t) : D.t option =
  Smt.step ();
  if depth <= 0 then (Smt.hit "--search-depth"; None)
  else
    let key =
      String.concat "|"
        (string_of_int (List.length !contracts) :: string_of_int (List.length !loops) :: Seq.to_string s
        :: List.map string_of_st used)
    in
    match Hashtbl.find_opt search_failed key with
    | Some d when d >= depth -> None
    | _ ->
        let r =
          close s
          |? (fun () -> match invertible s with Some a -> all s a (search (depth - 1) used) | None -> None)
          |? (fun () -> match prefix_step s with Some a -> one s a (search (depth - 1) used) | None -> None)
          |? (fun () -> star depth used s)
          |? (fun () -> witness depth used s)
          |? fun () -> by_basic s
        in
        if Option.is_none r then Hashtbl.replace search_failed key depth;
        r

(** A membership x in z.a* (a the letter of the iterations): the invariant
    of a record at the frame z. *)
and star depth used s =
  let stars =
    FS.fold (fun f acc -> match f with Mem (x, zz, RStar a) when not (List.mem x used) -> (x, zz, a) :: acc | _ -> acc) s.ante []
    |> List.sort (fun (_, (a : st), _) (_, (b : st), _) -> compare (List.length a.path) (List.length b.path))
  in
  match stars with
  | [] -> None
  | (x, zz, step) :: _ ->
      let used = x :: used in
      let tries =
        List.concat_map
          (fun l ->
            match l.inv_lemma with
            | Some n -> List.map (fun a -> (l, n, a)) (assignments ~shapes:l.r.shapes l.r.params (param_candidates s))
            | None -> [])
          (List.filter (fun l -> l.r.step = step)
             (match List.assoc_opt zz (frames s) with
             | Some (q : Program.proc) -> List.filter (fun l -> l.r.g.id = q.id) !loops
             | None -> !loops))
      in
      List.find_map
        (fun (l, n, eta) ->
          let f = subst_sf ~st:eta (chi_x l.r zz zz) in
          tr "invariant %s at %s" l.r.rname (string_of_st zz);
          (* X(zz), by a cut whose first premise is a basic dependent
             assertion *)
          let rec cuts fs (s : Seq.t) k =
            match fs with
            | [] -> k s
            | f :: rest when FS.mem f s.ante -> cuts rest s k
            | f :: rest -> cut_with s f ~first:(fun p1 -> by_basic ~focus:[ f ] ~label:".init" p1) (fun s2 -> cuts rest s2 k)
          in
          cuts [ f ] s (fun s2 ->
              let eta = (xv, x) :: (mv, zz) :: (Plan.zv, zz) :: eta in
              use_lemma s2 n eta (function [ p ] -> Option.map (fun d -> [ d ]) (search (depth - 1) used p) | _ -> None)))
        tries
      |? fun () -> search (depth - 1) used s

(** Witnesses for exists<w> in the succedent; a missing Q(tau.w) is a basic
    dependent assertion. *)
and witness depth used s =
  FS.elements s.succ
  |> List.find_map (fun f ->
         match f with
         | Lab (tau, ExB (r, _, _)) when not (isQ f) -> (
             match K.word_of r with
             | Some w -> (
                 let t' = st_append tau w in
                 let q = mkQ t' in
                 let go s' = match try_ (fun () -> K.witness_r s' f t') with Some a -> one s' a (search (depth - 1) used) | None -> None in
                 if Seq.hasQ s t' then go s
                 else cut_with s q ~first:(fun p1 -> by_basic ~focus:[ q ] ~label:".state" p1) go)
             | None -> None)
         | _ -> None)

(* ------------------------------------------------------------------------- *)
(* Cyclist's search                                                          *)
(* ------------------------------------------------------------------------- *)

(* The cycles of the loop lemmas and of recursion are found by Cyclist's
   prover (Prover.idfs, iterative deepening). The rules are kernel rules; two macro
   rules stand for symbolic execution (a cut with a planned formula whose
   first premise is a basic dependent assertion, and closing a leaf by
   one). A back-link is weakening and substitution followed by a link to an
   ancestor with an equal sequent, as in Cyclist's first-order prover;
   Cyclist checks the global thread condition when it adds one. Every node
   records its kernel application, and the proof found is rebuilt as a
   derivation, so nothing here is trusted. The cuts of rigid formulas that
   arith proves are one step of the search, so its depth counts choices.
   The depth bound is [cyc_bound] (--invariant-depth, default 24) for loops;
   for recursion it grows with the call sites of the group (see
   [recursion_bound]). *)

module CRule = Generic.Proofrule.Make (Seq)
module CProver = Generic.Prover.Make (Seq)
module CProof = CProver.Proof
module CNode = Generic.Proofnode.Make (Seq)

(** The depth bound of Cyclist's search for an invariant lemma (and the
    other cyclic searches without one of their own), cyclist qda prove
    --invariant-depth. *)
let cyc_bound = ref 24

(** The depth bound for a recursion through [sites] call sites: the depth of
    the proof grows with them (about 9 + 2 per call site in the examples),
    so the bound does too, with room to spare: [recursion_depth] + 4 per
    call site (--recursion-depth, --recursion-depth-per-call). *)
let recursion_depth = ref 12
let recursion_depth_per_call = ref 4
let recursion_bound sites = !recursion_depth + (!recursion_depth_per_call * sites)

(** The depth of the derivation of the hypotheses of a body specification
    from contracts (--body-depth). *)
let body_depth = ref 24

(** A step of a Cyclist node: the kernel application, and the premises
    (by index) already closed by a derivation; these are not in the
    Cyclist proof. *)
type cstep = { capp : K.app; cdone : (int * D.t) list }

let csteps : (string, cstep) Hashtbl.t = Hashtbl.create 256
let cclosed : (string, D.t) Hashtbl.t = Hashtbl.create 64
let cctr = ref 0
let cname n =
  (* every rule application of a Cyclist search is a step of the budget *)
  Smt.step ();
  incr cctr;
  Printf.sprintf "%s#%d" n !cctr

(** cyclist qda prove --trace-cyclic *)
let c_debug = ref false

let c_inf ?(cdone = []) (a : K.app) =
  let d = cname a.name in
  if !c_debug then prerr_endline ("[cyc] " ^ d ^ " on " ^ Seq.to_string a.conc);
  Hashtbl.replace csteps d { capp = a; cdone };
  (List.filteri (fun i _ -> not (List.mem_assoc i cdone)) a.prems, d)

let c_ax (d : D.t) =
  let n = cname "closed" in
  Hashtbl.replace cclosed n d;
  n

(** The substitutions of the state variables of [t] by states of [s] (or
    themselves) under which every formula of [t] is in [s]. A variable v
    with a formula Q(v.w) in [t] can only become a state c with Q(c.w) in
    [s]; the formulas of [t] without a variable must be in [s] as they are. *)
let c_matches (s : Seq.t) (t : Seq.t) =
  let vars = Seq.state_vars t in
  let fixed f = fst (fv_sf f) = [] in
  if FS.cardinal t.ante > FS.cardinal s.ante
     || not (FS.for_all (fun f -> (not (fixed f)) || FS.mem f s.ante) t.ante && FS.for_all (fun f -> (not (fixed f)) || FS.mem f s.succ) t.succ)
  then []
  else
    let qs_of (x : Seq.t) = FS.fold (fun f acc -> match destQ f with Some y -> y :: acc | None -> acc) x.ante [] in
    let s_qs = qs_of s and t_qs = qs_of t in
    let cands v =
      let own = List.filter (fun (y : st) -> y.base = SV v) t_qs in
      if own = [] then None
      else
        let for_q (y : st) =
          let n = List.length y.path in
          List.filter_map
            (fun (x : st) ->
              let m = List.length x.path in
              if m < n then None
              else
                let pre = List.filteri (fun i _ -> i < m - n) x.path and suf = List.filteri (fun i _ -> i >= m - n) x.path in
                if suf = y.path then Some { x with path = pre } else None)
            s_qs
          |> List.sort_uniq compare
        in
        Some (List.fold_left (fun acc y -> List.filter (fun c -> List.mem c (for_q y)) acc) (for_q (List.hd own)) (List.tl own))
    in
    let all_states =
      lazy
        (FS.fold (fun f acc -> match f with Mem (a, b, _) -> a :: b :: acc | _ -> ( match destQ f with Some x -> x :: acc | None -> acc)) s.ante []
        |> List.concat_map (fun (x : st) -> List.init (List.length x.path + 1) (fun n -> { x with path = List.filteri (fun i _ -> i < n) x.path }))
        |> List.sort_uniq compare)
    in
    let rec go = function
      | [] -> [ [] ]
      | v :: vs ->
          let cs = match cands v with Some cs -> cs | None -> sv v :: Lazy.force all_states in
          List.concat_map (fun x -> List.map (fun r -> (v, x) :: r) (go vs)) cs
    in
    go vars
    |> List.filter_map (fun sigma ->
           let sigma = List.filter (fun (v, x) -> x <> sv v) sigma in
           match Seq.subst ~st:sigma t with
           | t' when FS.subset t'.ante s.ante && FS.subset t'.succ s.succ -> Some (sigma, t')
           | _ -> None
           | exception _ -> None)

(* the same matches are asked for at every bound of the iterative deepening *)
let c_match_cache : (string, ((string * st) list * Seq.t) list) Hashtbl.t = Hashtbl.create 256

let c_matches_memo s t =
  let key = Seq.to_string s ^ "\n|\n" ^ Seq.to_string t in
  match Hashtbl.find_opt c_match_cache key with
  | Some r -> r
  | None ->
      let r = c_matches s t in
      Hashtbl.replace c_match_cache key r;
      r

let c_backlink idx prf =
  let src = CProof.get_seq idx prf in
  CRule.ancestor_nodes idx prf
  |> List.concat_map (fun t ->
         let tseq = CProof.get_seq t prf in
         c_matches_memo src tseq
         |> List.concat_map (fun (sigma, t') ->
                CRule.sequence
                  [
                    (if Seq.equal src t' then CRule.identity
                     else CRule.mk_infrule (fun s -> match try_ (fun () -> K.wk s t') with Some a -> [ c_inf a ] | None -> []));
                    (if sigma = [] then CRule.identity
                     else CRule.mk_infrule (fun s -> match try_ (fun () -> K.subst s tseq ~st:sigma ~lv:[]) with Some a -> [ c_inf a ] | None -> []));
                    CRule.mk_backrule true (fun _ _ -> [ t ]) (fun s s' -> if Seq.equal s s' then [ (Generic.Tagpairs.mk (Seq.tags s), "back-link") ] else []);
                  ]
                  idx prf))

(** arith on the first premises of cuts, which iterative deepening meets
    again at every bound. *)
let c_arith : (string, K.app option) Hashtbl.t = Hashtbl.create 64

(** A rule from kernel applications; one without premises closes the node. *)
let c_apps (f : Seq.t -> K.app list) : CRule.t =
 fun idx prf ->
  let s = CProof.get_seq idx prf in
  f s
  |> List.map (fun (a : K.app) ->
         if a.prems = [] then ([], CProof.add_axiom idx (c_ax (D.axiom s a)) prf)
         else
           let prems, d = c_inf a in
           CProof.add_inf idx d prems prf)

(** A lemma under a substitution, with its hypotheses added first (as
    [use_lemma]); only if it adds something. *)
let c_lemma name eta : CRule.t =
  let l = Hashtbl.find proved name in
  let hyps = List.map (fun (n, e) -> (n, List.map (fun (x, t) -> (x, subst_st_st eta [] t)) e)) l.hyps in
  let hyp (n, e) =
    CRule.attempt (c_apps (fun s -> match try_ (fun () -> K.lemma s n ~st:e ~lv:[]) with Some ({ prems = [ _ ]; _ } as a) -> [ a ] | _ -> []))
  in
  let main =
    c_apps (fun s ->
        match try_ (fun () -> K.lemma s name ~st:eta ~lv:[]) with
        | Some a when a.prems = [] || List.exists (fun (p, _, _) -> not (Seq.equal p s)) a.prems -> [ a ]
        | _ -> [])
  in
  CRule.sequence (List.map hyp hyps @ [ main ])

(** The rules. [cuts s]: planned formulas to cut in at [s] (the first one
    missing is cut, both premises are searched); [basic_cuts s]: planned
    formulas whose first premise is a basic dependent assertion;
    [lemmas s]: lemma instances to apply; [splits s]: rigid disjunctions
    to split by cases when they are in the antecedent; [basic]: a leaf may be closed by a
    basic dependent assertion. *)
let c_rules ?(cuts = fun _ -> []) ?(basic_cuts = fun _ -> []) ?(lemmas = fun _ -> []) ?(splits = fun _ -> []) ?(gens = fun _ -> []) ?(star_l = true) ?(basic = true) () =
  (* id and mem_ax only: arith on a goal that stays in the succedent would
     be tried at every node and every depth *)
  let ax =
    CRule.mk_axiom (fun s ->
        match try_ (fun () -> K.id s) with
        | Some a -> Some (c_ax (D.axiom s a))
        | None -> Option.map (fun a -> c_ax (D.axiom s a)) (try_ (fun () -> K.mem_ax s)))
  in
  let one_app f = c_apps (fun s -> Option.to_list (f s)) in
  let missing s = List.filter (fun f -> not (FS.mem f s.Seq.ante || FS.mem f s.Seq.succ)) in
  let star =
    c_apps (fun s ->
        FS.elements s.ante
        |> List.filter_map (function
             | Mem (_, _, RStar _) as f -> try_ (fun () -> K.star_l ~fresh:(fresh s "mu") s f)
             | _ -> None))
  in
  (* the first missing formula that can be cut: a rigid one only if arith
     proves it (cut_arith) *)
  let cut_app s f =
    match try_ (fun () -> K.cut s f) with
    | Some ({ prems = [ (p1, _, _); _ ]; _ } as a) when is_rigid_sf f -> (
        let g = match f with Lab (_, g) -> g | _ -> Tru in
        let key = Seq.to_string p1 in
        let b =
          match Hashtbl.find_opt c_arith key with
          | Some r -> r
          | None ->
              let r = try_ (fun () -> K.arith ~goals:[ g ] p1) in
              Hashtbl.replace c_arith key r;
              r
        in
        match b with Some b -> Some (c_inf ~cdone:[ (0, D.axiom p1 b) ] a) | None -> None)
    | Some a -> Some (c_inf a)
    | None -> None
  in
  (* the cuts of rigid formulas that arith proves have no choice and one
     open premise: all of them at a node are one step of the search (so the
     depth counts choices); a cut with an open first premise is a step of its own *)
  let rigid_cut =
    CRule.mk_infrule (fun s ->
        Option.to_list (List.find_map (fun f -> if is_rigid_sf f then cut_app s f else None) (missing s (cuts s))))
  in
  let other_cut =
    CRule.mk_infrule (fun s ->
        Option.to_list (List.find_map (fun f -> if is_rigid_sf f then None else cut_app s f) (missing s (cuts s))))
  in
  let cut = CRule.first [ CRule.compose rigid_cut (CRule.repeat rigid_cut); other_cut ] in
  let bcut =
    CRule.mk_infrule (fun s ->
        missing s (basic_cuts s)
        |> List.filter_map (fun f ->
               match try_ (fun () -> K.cut s f) with
               | Some ({ prems = [ (p1, _, _); _ ]; _ } as a) -> (
                   match by_basic ~focus:[ f ] ~label:".cyc" p1 with Some d1 -> Some (c_inf ~cdone:[ (0, d1) ] a) | None -> None)
               | _ -> None))
  in
  let lem idx prf = List.concat_map (fun (n, eta) -> c_lemma n eta idx prf) (lemmas (CProof.get_seq idx prf)) in
  (* case split on a planned (rigid) disjunction, unless a case is already
     in the antecedent (the disjunction stays there after the split) *)
  let decided (s : Seq.t) = function
    | Lab (_, Or (a, b)) -> FS.mem (norm_sf (Lab (eps, a))) s.ante || FS.mem (norm_sf (Lab (eps, b))) s.ante
    | _ -> false
  in
  let split =
    one_app (fun s -> List.find_map (fun f -> if FS.mem f s.ante && not (decided s f) then try_ (fun () -> K.prop_l s f) else None) (splits s))
  in
  (* generalisation: wk to the sequent t' and subst with a sequent whose
     state variable stands for a state term of t' (a companion at a
     variable, to which later buds can link) *)
  let gen idx prf =
    let s = CProof.get_seq idx prf in
    gens s
    |> List.concat_map (fun (t', target, sigma) ->
           CRule.sequence
             [
               (if Seq.equal s t' then CRule.identity
                else CRule.mk_infrule (fun s -> match try_ (fun () -> K.wk s t') with Some a -> [ c_inf a ] | None -> []));
               CRule.mk_infrule (fun s -> match try_ (fun () -> K.subst s target ~st:sigma ~lv:[]) with Some a -> [ c_inf a ] | None -> []);
             ]
             idx prf)
  in
  let choices = CRule.choice ([ cut; bcut; lem ] @ (if star_l then [ star ] else []) @ [ gen ]) in
  let rules = [ c_backlink; one_app invertible; one_app prefix_step; split; choices ] in
  let rules = if basic then rules @ [ CRule.mk_axiom (fun s -> Option.map c_ax (by_basic s)) ] else rules in
  (ax, CRule.first rules)

(** The derivation of a Cyclist proof found with [c_rules]. *)
let c_to_deriv (prf : CProof.t) : D.t =
  let nodes = CProof.to_list prf in
  let targets =
    List.filter_map (fun (_, n) -> if CNode.is_backlink n then (let _, _, t, _ = CNode.dest_backlink n in Some t) else None) nodes
  in
  let lbl i = "n" ^ string_of_int i in
  let rec go idx =
    let n = CProof.find idx prf in
    let s = CNode.get_seq n in
    let d =
      if CNode.is_backlink n then (let _, _, t, _ = CNode.dest_backlink n in D.bud s (lbl t))
      else if CNode.is_axiom n then (
        let _, descr = CNode.dest n in
        match Hashtbl.find_opt cclosed descr with Some d -> d | None -> raise (D.Mismatch ("cyclist: unknown axiom " ^ descr)))
      else if CNode.is_inf n then (
        let _, descr, kids, _ = CNode.dest_inf n in
        let st = match Hashtbl.find_opt csteps descr with Some st -> st | None -> raise (D.Mismatch ("cyclist: unknown step " ^ descr)) in
        let kids = ref (List.map go kids) in
        let ds =
          List.mapi
            (fun i _ ->
              match List.assoc_opt i st.cdone with
              | Some d -> d
              | None -> ( match !kids with k :: r -> kids := r; k | [] -> raise (D.Mismatch "cyclist: premises")))
            st.capp.prems
        in
        D.rule s st.capp ds)
      else raise (D.Mismatch "cyclist: open node")
    in
    if List.mem idx targets then D.with_label (lbl idx) d else d
  in
  go 0

let cyc_search ?bound ?cuts ?basic_cuts ?lemmas ?splits ?gens ?star_l ?basic (s : Seq.t) : D.t option =
  (* the option of the bound: a recursion has its own *)
  let what = if bound = None then "--invariant-depth" else "--recursion-depth" in
  let bound = match bound with Some b -> b | None -> !cyc_bound in
  let ax, r = c_rules ?cuts ?basic_cuts ?lemmas ?splits ?gens ?star_l ?basic () in
  let t0 = Unix.gettimeofday () and n0 = !cctr in
  CProver.last_search_depth := 0;
  ignore n0;
  st_search_start := Some (t0, !cctr);
  st_rounds := [];
  (* the iterative deepening of CProver.idfs 1 bound, round by round *)
  let rec rounds b =
    Smt.step ();
    Smt.note_max ("Cyclist depth (" ^ what ^ ")") (b - 1);
    if b > bound then (Smt.hit what; None)
    else
      let tb = Unix.gettimeofday () and nb = !cctr in
      let res = CProver.idfs b b ax r s in
      st_rounds := (b, !cctr - nb, Unix.gettimeofday () -. tb) :: !st_rounds;
      match res with Some _ -> res | None -> rounds (b + 1)
  in
  let res = rounds 1 in
  st_search_start := None;
  st_searches := (!st_search_what, Unix.gettimeofday () -. t0, List.rev !st_rounds, res <> None) :: !st_searches;
  match res with
  | Some prf ->
      tr "cyclist: proof of %d nodes at depth %d" (CProof.size prf) !CProver.last_search_depth;
      Some (c_to_deriv prf)
  | None ->
      tr "cyclist: no proof";
      None


(* ------------------------------------------------------------------------- *)
(* The invariant lemma                                                       *)
(* ------------------------------------------------------------------------- *)

let prove_invariant (r : Plan.record) : string option =
  let m = stv mv [] and x = stv xv [] in
  let comp = Seq.mk [ mkQ x; Mem (x, m, RStar r.step); chi_x r z m ] [ chi_x r z x ] in
  prefix_name := "basic." ^ r.rname;
  st_search_what := "invariant " ^ r.rname;
  (* induction over the iterations (Lemma 8.1 of [1]): the search finds
     *L, the step from m to the next iteration mu in m.$ (a basic
     dependent assertion) and the back-link to the companion *)
  let d =
    cyc_search comp ~basic_cuts:(fun s ->
        FS.fold (fun f acc -> match f with Mem (_, t, RStar a) when a = r.step -> chi_x r z t :: acc | _ -> acc) s.ante [])
  in
  match d with
  | Some d when D.check d && not (D.uses_program d) ->
      let n = "loop." ^ r.rname in
      register n comp (Cyclic d) [];
      Some n
  | Some _ ->
      tr "invariant %s: the derivation is not a proof" r.rname;
      None
  | None -> None

(* ------------------------------------------------------------------------- *)
(* The loop contract                                                         *)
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
(* Driver                                                                    *)
(* ------------------------------------------------------------------------- *)

(** The level of a procedure in the call graph: a procedure comes after the
    procedures it calls (through loop-free procedures; recursion ignored). *)
let level_of () =
  let prog = !K.prog in
  let reach (p : Program.proc) =
    List.filter_map
      (fun i ->
        match Plan.callee prog p i with
        | Some (q : Program.proc) -> Some q.id
        | None -> (
            (* a call of unknown code with a body specification *)
            match Program.stmt_at p i with Some (Program.Call (h, _)) when List.mem_assoc h !rely_edges -> Some h | _ -> None))
      (List.init (Program.n_of p) Fun.id)
    (* the procedures that it may call back *)
    @ List.filter_map (fun (f, g) -> if f = p.id then Some g else None) !rely_edges
  in
  (* the strongly connected components of the call graph (Tarjan): a
     component (a recursion) has the level 1 + the highest level of the
     components it calls, 0 without calls; within a component the
     procedures come in the order in which the depth-first search finishes
     them (a callee before its caller, the back edge of the cycle
     ignored) *)
  let index = Hashtbl.create 8 and low = Hashtbl.create 8 and on_stack = Hashtbl.create 8 and fin = Hashtbl.create 8 in
  let stack = ref [] and counter = ref 0 and finished = ref 0 and comp = Hashtbl.create 8 and ncomp = ref 0 in
  let rec strong (p : Program.proc) =
    Hashtbl.replace index p.id !counter;
    Hashtbl.replace low p.id !counter;
    incr counter;
    stack := p.id :: !stack;
    Hashtbl.replace on_stack p.id ();
    List.iter
      (fun h ->
        if not (Hashtbl.mem index h) then (
          strong (Program.find_proc prog h);
          Hashtbl.replace low p.id (min (Hashtbl.find low p.id) (Hashtbl.find low h)))
        else if Hashtbl.mem on_stack h then Hashtbl.replace low p.id (min (Hashtbl.find low p.id) (Hashtbl.find index h)))
      (reach p);
    Hashtbl.replace fin p.id !finished;
    incr finished;
    if Hashtbl.find low p.id = Hashtbl.find index p.id then (
      let rec pop () =
        match !stack with
        | h :: rest ->
            stack := rest;
            Hashtbl.remove on_stack h;
            Hashtbl.replace comp h !ncomp;
            if h <> p.id then pop ()
        | [] -> ()
      in
      pop ();
      incr ncomp)
  in
  let clevel = Hashtbl.create 8 in
  (* the components are a DAG: this ends *)
  let rec level_c c =
    match Hashtbl.find_opt clevel c with
    | Some l -> l
    | None ->
        let members = Hashtbl.fold (fun h c' acc -> if c' = c then h :: acc else acc) comp [] in
        let l =
          1
          + List.fold_left
              (fun acc h ->
                List.fold_left
                  (fun a h' -> match Hashtbl.find_opt comp h' with Some c' when c' <> c -> max a (level_c c') | _ -> a)
                  acc
                  (reach (Program.find_proc prog h)))
              (-1) members
        in
        Hashtbl.replace clevel c l;
        l
  in
  fun (p : Program.proc) ->
    if not (Hashtbl.mem index p.id) then strong p;
    (level_c (Hashtbl.find comp p.id), Hashtbl.find fin p.id)

(** Prove an assertion phi: first for any frame w (Q(w) => @w phi), which
    makes it a contract for the calls of its procedure, then for the root
    (=> @eps phi), from the general one where Q(eps) follows from the
    antecedent of phi, or directly. *)
let wv = "_w"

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
          one s app (fun p ->
              let q = mkQ x in
              cut_with p q
                ~first:(fun p1 ->
                  (* decompose the antecedent until Q(x) *)
                  (* each step decomposes the finite antecedent or adds
                     Q of a prefix: it ends without a bound *)
                  let rec dec p =
                      close p
                      |? (fun () -> match prefix_step p with Some a -> one p a dec | None -> None)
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

let root_instance name (f : form) : D.t option =
  let s = Seq.mk [] [ Lab (eps, f) ] in
  let via_general () = instance_at name f eps in
  via_general ()
  |? fun () ->
  prefix_name := "basic." ^ name ^ ".root";
  search !max_depth [] s

(* ------------------------------------------------------------------------- *)
(* Recursion                                                                 *)
(* ------------------------------------------------------------------------- *)

let uv = "_u"

(** A goal about frames inside a frame [own]: hypotheses R_j of a body
    specification, each by exists-alpha-R with the witness [own].0
    ([Q] of it by a basic dependent assertion, rule frame), [alpha]R with a
    fresh frame sigma and the contract of G_j at sigma (->L); the
    propositional steps between them, and id. *)
let by_contracts ~(own : st) =
  let lemmas_of g = List.filter_map (fun c -> if c.cproc = g then Some c.cname else None) !contracts in
  let rec go depth (s : Seq.t) : D.t option =
    if depth = 0 then (Smt.hit "--body-depth"; None)
    else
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
                         match try_ (fun () -> K.lemma s cn ~st:[ (wv, x) ] ~lv:[]) with
                         | Some ({ prems = [ (p1, _, _) ]; _ } as a1) -> (
                             match FS.elements (FS.diff p1.ante s.ante) with
                             | [ h ] when FS.mem h s.succ -> Option.map (fun d -> D.rule s a1 [ d ]) (close p1)
                             | [ (Lab (_, Imp _) as h) ] -> (
                                 match try_ (fun () -> K.imp_l p1 h) with
                                 | Some a2 -> Option.map (fun d -> D.rule s a1 [ d ]) (all p1 a2 (go (depth - 1)))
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
      match step with Some a -> all s a (go (depth - 1)) | None -> None
  in
  go


(** The hypotheses about the frames below of the assertions of the
    recursion being searched for, per procedure: the conjuncts [alpha] phi
    of their antecedents (such as the calls of a step function of the
    caller, examples/qda/libraries/fold_range.qda). They are part of the
    precondition, at the frame itself. *)
let frame_hyps : (int * form list) list ref = ref []

let frame_hyps_of id = Option.value ~default:[] (List.assoc_opt id !frame_hyps)

(** A recursion found by Cyclist's search (the recursion scheme, Thm. 8.2
    and Fig. 6 of [1]), for a group of procedures that call each other (p
    first, the others with their assertions) and a set of terms ts, the
    candidate threads. The basic dependent assertions [bases], [call_rel]
    and [bodies] are (B), (C) and (D) of Sect. 8.2 of [1]. The companion is

      R(u) = Q(u), @u tar = F, @u.0 pre, 0 <= @u.0 t1, ..., 0 <= @u.0 tk  =>  @u psi

    (a term without a base case for some procedure is dropped). For every
    call site and term it is proved once, as a basic dependent assertion,
    whether the term decreases (t' < t) or does not increase (t' <= t) when
    the call is reached; at every call x.i into the group the hypothesis
    @x.i(&tar == G /\ <0>(pre' /\ c) -> psi') has these comparisons as its condition c.
    Its derivation cuts them in (the thread pairs of Def. 6.8 of [1]) and splits on
    the sign of every term (a negative one: the base case of the callee).
    Cyclist's check of the global thread condition decides whether every
    cycle makes progress: this covers lexicographic orders and other
    combinations of terms that decrease at different calls, without
    choosing an order of the terms.

    A procedure of the group without an assertion ([through]) has no
    companion and no hypothesis: a call site is a path i.j... of calls from
    a procedure with an assertion through such procedures to one with an
    assertion (every cycle of the call graph passes through one), and the
    comparisons and the hypothesis are about the frame at its end.

    A procedure of the group with a body specification ([bodies_given],
    as unknown code) has the specification as its body (D), with the
    hypotheses R_j = @y [any*](&tar == G_j /\ <0>c_j -> psi_j) at a frame
    y of it: in the cycle, a frame sigma in y.(any* ) of G_j is a call
    site, and c_j gives the comparisons at sigma (about the entry y.0).
    Its base cases follow from the body and those of the G_j. *)
let prove_recursive_terms ?(others = []) ?(through = []) name (p : Program.proc) (a : form) (pre : form) (psi : form) (ts : term list) : D.t option =
  let u = sv uv and w = sv wv in
  (* the precondition &tar == F /\ <0>pre (and the rely hypotheses) at the
     frame x, decomposed *)
  let pre_fs (q : Program.proc) x pre_q =
    (K.tar_eq x q.id :: List.map (fun h -> at x h) (frame_hyps_of q.id)) @ if pre_q = Tru then [] else [ at (x +/ L 0) pre_q ]
  in
  tr "recursion %s with terms (%s), group %s, through %s" name (String.concat ", " (List.map string_of_term ts))
    (String.concat ", " (List.map (fun ((q : Program.proc), _, _) -> q.name) ((p, pre, psi) :: others)))
    (String.concat ", " (List.map (fun h -> (Program.find_proc !K.prog h).name) through));
  st_search_what := "recursion " ^ name ^ " / terms (" ^ String.concat ", " (List.map string_of_term ts) ^ ")";
  let tv_k t x = norm_sf (Lab (eps, le (Num 0) (dist_t (x +/ L 0) t))) in
  let neg_k t x = norm_sf (Lab (eps, lt (dist_t (x +/ L 0) t) (Num 0))) in
  let split_k t x = norm_sf (Lab (eps, Or (lt (dist_t (x +/ L 0) t) (Num 0), le (Num 0) (dist_t (x +/ L 0) t)))) in
  let members = (p, pre, psi) :: others in
  (* a procedure of the group with a body specification: its body (D) is
     the specification, not its code *)
  let given (q : Program.proc) = body_given q.id in
  (* the hypotheses R_j of a body specification at a frame y, with e := y.0 *)
  let rely_hyps y (q : Program.proc) =
    match given q with
    | Some (_, b) ->
        b.brelies
        (* about procedures of the group; the others have contracts, which
           give them in the body (D) *)
        |> List.filter (fun r -> List.exists (fun ((q' : Program.proc), _, _) -> q'.id = r.rg) members)
        |> List.map (fun r -> lab y (subst_form ~st:[ (r.re, y +/ L 0) ] (Box (r.rr, Imp (r.rga, r.rpsi)))))
    | None -> []
  in
  (* the frames sigma of G_j inside the frame y of such a procedure (sigma
     in y.(any* ), from a hypothesis R_j), with @sigma &tar == G_j *)
  let rely_frames (s : Seq.t) (y : st) (q : Program.proc) =
    match given q with
    | Some (_, b) ->
        FS.fold
          (fun f acc ->
            match f with
            | Mem (x, y', rel) when y' = y && x.path = [] -> (
                match List.find_opt (fun r -> r.rr = rel && FS.mem (K.tar_eq x r.rg) s.ante) b.brelies with Some r -> (x, r.rg) :: acc | None -> acc)
            | _ -> acc)
          s.ante []
    | None -> []
  in
  (* at a frame x of G_j inside a frame y of a procedure with a body
     specification (from R_j by a path), a contract of that procedure
     exists<0> e. [path](&tar == G_j -> <0>c) gives c at x.0 about y.0 (as
     the bound n of FOLD_RANGE at its calls of STEP,
     examples/qda/libraries/fold_range.qda): the comparisons there, by a cut whose
     first premise is a basic dependent assertion *)
  let bound_facts (s : Seq.t) (x : st) (y : st) yid g =
    let rels = FS.fold (fun f acc -> match f with Mem (x', y', r) when x' = x && y' = y -> r :: acc | _ -> acc) s.ante [] in
    let rec cj = function And (p, q) -> cj p @ cj q | f -> [ f ] in
    List.filter_map
      (fun (gl : Parse.goal) ->
        match gl.gform with
        | Imp (a, ExB (RLet (L 0), e, Box (r, Imp (ga, Dia (RLet (L 0), c)))))
          when List.mem r rels && Plan.pre_proc a = Some yid && Plan.pre_proc ga = Some g
               && List.for_all (function Cmp (Eq, (Tar | Num _), (Tar | Num _)) -> true | _ -> false) (cj a @ cj ga) ->
            Some (at (x +/ L 0) (subst_form ~st:[ (e, y +/ L 0) ] c))
        | _ -> None)
      (!all_goals @ !assumed_goals)
  in
  (* the body (D) of such a procedure, from its specification:
     Q(u), Q(u.0), the precondition, R_1, ..., R_k at u => @u psi *)
  let given_bodies =
    List.filter_map
      (fun ((q : Program.proc), pre_q, psi_q) ->
        match given q with
        | None -> None
        | Some (gname, _) -> (
            let seq = Seq.mk ((mkQ u :: mkQ (u +/ L 0) :: pre_fs q u pre_q) @ rely_hyps u q) [ lab u psi_q ] in
            let n = Printf.sprintf "%s.body.%s" !prefix_name q.name in
            let d =
              match try_ (fun () -> K.lemma seq gname ~st:[ (wv, u) ] ~lv:[]) with
              | Some ({ prems = [ (p1, _, _) ]; _ } as a1) -> (
                  match FS.elements (FS.diff p1.ante seq.ante) with
                  | [ f ] -> (
                      match try_ (fun () -> K.imp_l p1 f) with
                      | Some a2 ->
                          (* the left premise without the goal: the
                             hypotheses about procedures outside the group
                             by their contracts *)
                          let prem (p : Seq.t) =
                            let rest = FS.diff p.succ seq.succ in
                            close p
                            |? fun () ->
                            if FS.is_empty rest || FS.equal rest p.succ then by_contracts ~own:u !body_depth p
                            else
                              let p' = { p with succ = rest } in
                              Option.map (fun d -> D.rule p (K.wk p p') [ d ]) (by_contracts ~own:u !body_depth p')
                          in
                          Option.map (fun d -> D.rule seq a1 [ d ]) (all p1 a2 prem)
                      | None -> None)
                  | _ -> None)
              | _ -> None
            in
            match d with
            | Some d when D.check d ->
                register n seq (Cyclic d) [];
                Some (q.id, n)
            | _ ->
                tr "recursion %s: no body from the specification %s" name gname;
                None))
      members
  in
  let base_of (q : Program.proc) pre_q psi_q k t plain =
    match given q with
    | None ->
        let seq = Seq.mk ((mkQ u :: pre_fs q u pre_q) @ [ neg_k t u ]) [ lab u psi_q ] in
        basic_named seq (Printf.sprintf ".base.%s.%d" q.name k)
    | Some _ -> (
        (* (B) from the body: at a frame sigma of G_j inside u, c_j gives
           t < 0 there too (the base case of G_j), or a contradiction *)
        match List.assoc_opt q.id given_bodies with
        | None -> None
        | Some body -> (
            let seq = Seq.mk ((mkQ u :: mkQ (u +/ L 0) :: pre_fs q u pre_q) @ [ neg_k t u ]) [ lab u psi_q ] in
            let n = Printf.sprintf "%s.base.%s.%d" !prefix_name q.name k in
            let pre_at x g =
              match List.find_opt (fun ((q' : Program.proc), _, _) -> q'.id = g) members with
              | Some (q', pre_g, _) -> pre_fs q' x pre_g
              | None -> []
            in
            let d =
              cyc_search seq ~basic:true ~star_l:false
                ~basic_cuts:(fun s -> List.concat_map (fun (x, g) -> bound_facts s x u q.id g) (rely_frames s u q))
                ~cuts:(fun s ->
                  match rely_frames s u q with
                  | [] -> rely_hyps u q
                  | xs -> List.concat_map (fun (x, g) -> pre_at x g @ [ neg_k t x ]) xs)
                ~lemmas:(fun s ->
                  (body, [ (uv, u) ])
                  :: List.concat_map
                       (fun (x, g) ->
                         List.filter_map (fun ((id, k'), b) -> if id = g && k' = k then Option.map (fun n -> (n, [ (uv, x) ])) b else None) plain)
                       (rely_frames s u q))
            in
            match d with
            | Some d when D.check d && not (D.uses_program d) ->
                register n seq (Cyclic d) [];
                Some n
            | _ -> None))
  in
  let plain_bases =
    List.concat_map
      (fun ((q : Program.proc), pre_q, psi_q) -> if given q <> None then [] else List.mapi (fun k t -> ((q.id, k), base_of q pre_q psi_q k t [])) ts)
      members
  in
  let bases =
    plain_bases
    @ List.concat_map
        (fun ((q : Program.proc), pre_q, psi_q) ->
          if given q = None then [] else List.mapi (fun k t -> ((q.id, k), base_of q pre_q psi_q k t plain_bases)) ts)
        members
  in
  (* a term without a base case for some procedure is dropped (it is only a
     candidate thread) *)
  let ok_k k = List.for_all (fun ((_, k'), n) -> k' <> k || n <> None) bases in
  let keep = List.filteri (fun k _ -> ok_k k) ts in
  if keep = [] then None
  else
    let renum = List.filteri (fun k _ -> ok_k k) (List.init (List.length ts) Fun.id) in
    let bases =
      List.filter_map
        (fun ((id, k), n) ->
          let rec index i = function [] -> None | x :: r -> if x = k then Some i else index (i + 1) r in
          match (n, index 0 renum) with Some n, Some k' -> Some ((id, k'), n) | _ -> None)
        bases
    in
    let ts = keep in
    tr "recursion %s: thread terms %s" name (String.concat ", " (List.map string_of_term ts));
    let member id = List.find_opt (fun ((q : Program.proc), _, _) -> q.id = id) members in
    (* the procedure of the frame x, for u a frame of [root] (default: the
       first procedure of the group) *)
    let rec id_of ?(root = List.hd members) ?s (x : st) =
      let (r : Program.proc), _, _ = root in
      if x = u then Some r.id
      else
        match K.split_last x with
        | Some (y, L i) -> (
            match id_of ~root ?s y with Some h -> Plan.callee_id (Program.find_proc !K.prog h) i | None -> None)
        | Some _ -> None
        | None -> (
            match s with
            | Some s -> (
                match rely_parent ~root s x with
                | Some (_, g) -> Some g
                | None ->
                    (* a companion at a fresh variable (generalisation) *)
                    List.find_map (fun ((q : Program.proc), _, _) -> if FS.mem (K.tar_eq x q.id) s.ante then Some q.id else None) members)
            | None -> None)
    (* a frame sigma of G inside a frame y of a procedure with a body
       specification (sigma in y.(any* ), from a hypothesis R_j): y and G *)
    and rely_parent ?root (s : Seq.t) (x : st) =
      if x.path <> [] then None
      else
        FS.elements s.ante
        |> List.find_map (function
             | Mem (x', y, _) when x' = x -> (
                 match id_of ?root ~s y with
                 | Some h -> (
                     match member h with
                     | Some (q, _, _) -> List.find_map (fun (x'', g) -> if x'' = x && member g <> None then Some (y, g) else None) (rely_frames s y q)
                     | None -> None)
                 | None -> None)
             | _ -> None)
    in
    let proc_of ?root ?s x = match id_of ?root ?s x with Some h -> member h | None -> None in
    (* the frame at the end of the call site [path] from x *)
    let ext x path = List.fold_left (fun x i -> x +/ L i) x path in
    let site_name path = String.concat "." (List.map string_of_int path) in
    (* the call sites of q: paths of calls through the procedures of
       [through] to a procedure with an assertion *)
    let rec paths_from (q : Program.proc) seen =
      List.concat_map
        (fun i ->
          match Plan.callee_id q i with
          | Some h when member h <> None -> [ [ i ] ]
          | Some h when List.mem h through && not (List.mem h seen) ->
              List.map (fun path -> i :: path) (paths_from (Program.find_proc !K.prog h) (h :: seen))
          | _ -> [])
        (List.init (Program.n_of q) Fun.id)
    in
    let calls_of (q : Program.proc) = if given q <> None then [] else paths_from q [] in
    (* the caller of a frame x of a procedure with an assertion: the
       nearest such frame y above it, and the call site from y to x *)
    let site ?s (x : st) =
      if proc_of ?s x = None then None
      else
        match (s, x.path) with
        | Some s, [] -> Option.map (fun (y, _) -> (y, [])) (rely_parent s x)
        | _ ->
            let rec go y acc =
              match K.split_last y with
              | Some (y', L i) -> ( match proc_of ?s y' with Some _ -> Some (y', i :: acc) | None -> go y' (i :: acc))
              | _ -> None
            in
            go x []
    in
    (* the conditions, relative to the callee's entry, about the caller's entry x.0 *)
    let le_rel x t = le t (AtT (x +/ L 0, t)) and lt_rel x t = lt t (AtT (x +/ L 0, t)) in
    (* the comparisons that hold at the call x.i of q when it is reached, proved once per call site and term (a basic dependent
       assertion at a frame u of q); the hypothesis at the call has them as
       its condition, so Symex proves them where it uses it *)
    (* the conjuncts of pre that a comparison of the terms ts' may need:
       those about their variables, and the scalar ones (without
       quantifiers, arrays, Perm or relation symbols); the others are
       rarely needed and costly, and without them the comparison is the
       same for contracts of a procedure with different preconditions *)
    let pre_of pre_q ts' =
      let vt = List.fold_left Plan.cur_vars_t [] ts' in
      let rec scalar_t = function
        | Var (_, Num 0) | Num _ | LV _ -> true
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> scalar_t a && scalar_t b
        | Neg a | Abs a -> scalar_t a
        | AtT (_, a) -> scalar_t a
        | _ -> false
      in
      let rec scalar = function
        | Cmp (_, a, b) -> scalar_t a && scalar_t b
        | Not g -> scalar g
        | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> scalar a && scalar b
        | Tru | Fls -> true
        | _ -> false
      in
      let rec conjs = function And (a, b) -> conjs a @ conjs b | Tru -> [] | g -> [ g ] in
      conj (List.filter (fun c -> scalar c || List.exists (fun x -> List.mem x vt) (Plan.cur_vars_f [] c)) (conjs pre_q))
    in
    let rel_cache = Hashtbl.create 16 in
    let call_rel (q : Program.proc) pre_q i t =
      let key = (q.id, i, t) in
      let callee = ext u i +/ L 0 in
      match Hashtbl.find_opt rel_cache key with
      | Some r -> r
      | None ->
          let pre_t = pre_of pre_q [ t ] in
          let holds c lbl =
            let goal = norm_sf (Lab (eps, c (dist_t callee t) (dist_t (u +/ L 0) t))) in
            by_basic ~label:lbl (Seq.mk ((mkQ u :: pre_fs q u pre_t) @ [ mkQ callee ]) [ goal ]) <> None
          in
          let r =
            if holds lt (Printf.sprintf ".call.%s.%s.lt" q.name (site_name i)) then Some `Lt
            else if holds le (Printf.sprintf ".call.%s.%s.le" q.name (site_name i)) then Some `Le
            else None
          in
          tr "recursion %s: at %s line %s, %s %s" name q.name (site_name i) (string_of_term t)
            (match r with Some `Lt -> "decreases" | Some `Le -> "does not increase" | None -> "-");
          Hashtbl.replace rel_cache key r;
          r
    in
    let disj = function [] -> Fls | f :: r -> List.fold_left (fun a b -> Or (a, b)) f r in
    (* decrease per path: at a call site where no term decreases but
       several do not increase, one of them decreases (on every path
       through the body to the call); the hypothesis has this disjunction
       in its condition, and the search splits it *)
    let disj_cache = Hashtbl.create 8 in
    let disj_rel (q : Program.proc) pre_q i =
      let key = (q.id, i) in
      match Hashtbl.find_opt disj_cache key with
      | Some r -> r
      | None ->
          let rels = List.map (fun t -> (t, call_rel q pre_q i t)) ts in
          let les = List.filter_map (fun (t, r) -> if r = Some `Le then Some t else None) rels in
          let r =
            if List.exists (fun (_, r) -> r = Some `Lt) rels || List.length les < 2 then None
            else
              let callee = ext u i +/ L 0 in
              let goal = norm_sf (Lab (eps, disj (List.map (fun t -> lt (dist_t callee t) (dist_t (u +/ L 0) t)) les))) in
              if by_basic ~label:(Printf.sprintf ".call.%s.%s.or" q.name (site_name i)) (Seq.mk ((mkQ u :: pre_fs q u (pre_of pre_q les)) @ [ mkQ callee ]) [ goal ]) <> None
              then Some les
              else None
          in
          tr "recursion %s: at %s line %s, %s" name q.name (site_name i)
            (match r with Some les -> "one of " ^ String.concat ", " (List.map string_of_term les) ^ " decreases" | None -> "no decrease per path");
          Hashtbl.replace disj_cache key r;
          r
    in
    (* a term that decreases at no call site (not even per path) cannot
       progress on a cycle *)
    let useful t =
      List.exists
        (fun ((q : Program.proc), pre_q, _) ->
          List.exists
            (fun i -> call_rel q pre_q i t = Some `Lt || match disj_rel q pre_q i with Some les -> List.mem t les | None -> false)
            (calls_of q)
          || given q <> None)
        members
    in
    let ts, bases =
      let k_of t = let rec go i = function [] -> -1 | x :: r -> if x = t then i else go (i + 1) r in go 0 ts in
      let dropped = List.filter (fun t -> not (useful t)) ts in
      if dropped = [] then (ts, bases)
      else (
        tr "recursion %s: dropped %s (no decrease at a call)" name (String.concat ", " (List.map string_of_term dropped));
        let ks = List.map k_of dropped in
        (List.filter useful ts, List.filter (fun ((_, k), _) -> not (List.mem k ks)) bases))
    in
    if ts = [] then None else
    let conds_at ?root ?s x i =
      match proc_of ?root ?s x with
      | Some (q, pre_q, _) ->
          [ conj
              (List.filter_map (fun t -> match call_rel q pre_q i t with Some `Lt -> Some (lt_rel x t) | Some `Le -> Some (le_rel x t) | None -> None) ts
              @ match disj_rel q pre_q i with Some les -> [ disj (List.map (lt_rel x) les) ] | None -> []) ]
      | None -> [ Tru ]
    in
    let hyps_at ?root ?s x i =
      match proc_of ?root ?s (ext x i) with
      | Some (g, pre_g, psi_g) ->
          let entry c = match (pre_g, c) with Tru, Tru -> [] | _, Tru -> [ Dia (RLet (L 0), pre_g) ] | Tru, _ -> [ Dia (RLet (L 0), c) ] | _ -> [ Dia (RLet (L 0), And (pre_g, c)) ] in
          List.map
            (fun c -> lab (ext x i) (Imp (conj ((Cmp (Eq, Tar, Num g.id) :: frame_hyps_of g.id) @ entry c), psi_g)))
            (conds_at ?root ?s x i)
      | None -> []
    in
    (* the decrease per path at a call x = y.i, as a disjunction to split *)
    let disj_at ?s x =
      match (match s with Some s when rely_parent s x <> None -> None | _ -> site ?s x), proc_of ?s x with
      | Some (y, i), Some _ -> (
          match proc_of y with
          | None -> []
          | Some (q, pre_q, _) ->
          match disj_rel q pre_q i with
          | Some les -> [ norm_sf (Lab (eps, disj (List.map (fun t -> lt (dist_t (x +/ L 0) t) (dist_t (y +/ L 0) t)) les))) ]
          | None -> [])
      | _ -> []
    in
    (* the comparisons at a call x = y.i, as thread pairs *)
    let cmps y x =
      List.concat_map
        (fun t ->
          [ norm_sf (Lab (eps, lt (dist_t (x +/ L 0) t) (dist_t (y +/ L 0) t))); norm_sf (Lab (eps, le (dist_t (x +/ L 0) t) (dist_t (y +/ L 0) t))) ])
        ts
    in
    let states (s : Seq.t) =
      FS.fold (fun f acc -> match destQ f with Some x -> x :: acc | None -> acc) s.ante []
      |> List.concat_map (fun (x : st) -> List.init (List.length x.path + 1) (fun n -> { x with path = List.filteri (fun i _ -> i < n) x.path }))
      |> List.sort_uniq compare
    in
    let labelled (s : Seq.t) x = FS.exists (function Lab (y, _) -> y = x | _ -> false) s.succ in
    let tvs x = List.map (fun t -> tv_k t x) ts in
    let undecided (s : Seq.t) x = List.filter (fun t -> not (FS.mem (tv_k t x) s.ante || FS.mem (neg_k t x) s.ante)) ts in
    let comp = Seq.mk ((mkQ u :: (if given p <> None then [ mkQ (u +/ L 0) ] else []) @ pre_fs p u pre) @ tvs u) [ lab u psi ] in
    let frames (s : Seq.t) =
      List.filter_map
        (fun x ->
          match proc_of ~s x with
          | Some (q, pre_q, _) when Seq.hasQ s x && List.for_all (fun f -> FS.mem f s.ante) (pre_fs q x pre_q @ tvs x) && labelled s x -> Some (x, q)
          | _ -> None)
        (states s)
      |> List.sort (fun ((a : st), _) ((b : st), _) -> compare (List.length b.path) (List.length a.path))
    in
    let lemmas (s : Seq.t) =
      List.concat_map
        (fun x ->
          match proc_of ~s x with
          | Some (q, _, _) -> List.filter_map (fun ((id, _), n) -> if id = q.id then Some (n, [ (uv, x) ]) else None) bases
          | None -> [])
        (states s)
    in
    (* the body of every procedure of the group, as a basic dependent
       assertion (one symbolic execution): if the calls into the group keep
       their contracts (the hypotheses at the calls), the frame u keeps its
       own *)
    let bodies =
      List.map
        (fun (((q : Program.proc), pre_q, psi_q) as m) ->
          match List.assoc_opt q.id given_bodies with
          | Some n -> (q.id, Some n)
          | None when given q <> None -> (q.id, None)
          | None ->
          let hs = List.concat_map (hyps_at ~root:m u) (calls_of q) in
          let seq = Seq.mk ((mkQ u :: pre_fs q u pre_q) @ hs) [ lab u psi_q ] in
          let n = Printf.sprintf "%s.body.%s" !prefix_name q.name in
          ( q.id,
            match K.find_lemma n with
            | Some l when Seq.equal l.lseq seq -> Some n
            | _ -> (
                match by_basic ~label:".body" seq with
                | Some d when D.check d ->
                    register n seq (Basic d) [];
                    Some n
                | _ -> None) ))
        members
    in
    (* the cycle without symbolic execution: at a companion frame x the
       hypotheses at its calls are cut in and the body closes; a hypothesis
       @x.i(&tar == G /\ <0>(pre /\ c) -> psi) is decomposed, Q(x.i) follows
       from Q(x.i.0) by prefix (not by tar-Q, a program rule), and the signs of the
       terms at x.i.0 are split: a negative one closes by a base case, else
       the companion of G at x.i closes by a back-link *)
    let logical () =
      if List.exists (fun (_, b) -> b = None) bodies then None
      else (
        st_search_what := "recursion (logical) " ^ name;
        let called (s : Seq.t) =
          List.filter_map
            (fun (x : st) ->
              match (site ~s x, proc_of ~s x) with
              | Some _, Some (g, _, _) when FS.mem (K.tar_eq x g.id) s.ante && labelled s x -> Some x
              | _ -> None)
            (List.sort_uniq compare
               (FS.fold (fun f acc -> match f with Lab (x, _) -> x :: acc | _ -> acc) (FS.union s.ante s.succ) []))
        in
        cyc_search comp ~basic:false
          ~basic_cuts:(fun s ->
            List.concat_map
              (fun (x : st) -> match rely_parent s x with Some (y, g) -> bound_facts s x y (Option.value ~default:(-1) (id_of ~s y)) g | None -> [])
              (called s))
          ~bound:
            (recursion_bound
               (List.fold_left
                  (fun a ((q : Program.proc), _, _) ->
                    (* the hypotheses of a body specification count as call sites *)
                    a + List.length (calls_of q) + match given q with Some (_, b) -> List.length b.brelies | None -> 0)
                  0 members))
          ~cuts:(fun s ->
            (* the hypotheses at the calls of a frame (the companion, or a
               frame of another procedure of the group), before any of them
               is decomposed *)
            List.concat_map
              (fun ((x : st), (q : Program.proc)) ->
                let cs = called s in
                let inside c = match rely_parent s c with Some (y, _) -> y = x | None -> false in
                if List.exists (fun i -> List.mem (ext x i) cs) (calls_of q) || List.exists inside cs then []
                else List.concat_map (hyps_at ~s x) (calls_of q) @ rely_hyps x q)
              (frames s)
            @ List.concat_map
                (fun (x : st) ->
                  match (site ~s x, proc_of ~s x) with
                  | Some (y, _), Some (g, pre_g, _) when Seq.hasQ s x ->
                      (* the precondition and the comparisons as the
                         companion has them, then the signs *)
                      (* 0 <= t directly where arith shows it (no branch), else the sign split *)
                      pre_fs g x pre_g @ cmps y x @ disj_at ~s x
                      @ List.map (fun t -> tv_k t x) (undecided s x)
                      @ List.map (fun t -> split_k t x) (undecided s x)
                  | _ -> [])
                (called s))
          ~splits:(fun s ->
            (* the decrease per path before the signs: a back-link before
               it would have no progress *)
            List.concat_map (disj_at ~s) (called s)
            @ List.concat_map (fun x -> List.map (fun t -> split_k t x) ts) (states s))
          ~gens:(fun s ->
            (* the companion of a procedure with a body specification at a
               frame x that is not a state variable: generalised to a fresh
               variable, so that the frames of it inside its own frames
               (calls back of itself) can link to it *)
            List.filter_map
              (fun ((x : st), (q : Program.proc)) ->
                match List.find_opt (fun ((q' : Program.proc), _, _) -> q'.id = q.id) members with
                | Some (_, pre_q, psi_q)
                  when given q <> None && x.path <> [] && Seq.hasQ s (x +/ L 0)
                       && not (List.exists (fun h -> FS.mem h s.ante || FS.mem h s.succ) (rely_hyps x q))
                       && not (List.exists (fun c -> match rely_parent s c with Some (y, _) -> y = x | None -> false) (called s)) ->
                    let at_ y = Seq.mk ((mkQ y :: mkQ (y +/ L 0) :: pre_fs q y pre_q) @ tvs y) [ lab y psi_q ] in
                    let yv = fresh s "y" in
                    Some (at_ x, at_ (sv yv), [ (yv, x) ])
                | _ -> None)
              (frames s))
          ~lemmas:(fun s ->
            List.concat_map
              (fun x ->
                match proc_of ~s x with
                | Some (q, _, _) -> List.filter_map (fun (id, b) -> if id = q.id then Option.map (fun n -> (n, [ (uv, x) ])) b else None) bodies
                | None -> [])
              (states s)
            @ lemmas s))
    in
    let d =
      match logical () with
      | Some d -> Some d
      | _ -> None
    in
    match d with
    | Some d when D.check d && not (D.uses_program d) -> (
        let n = "recursion." ^ name in
        register n comp (Cyclic d) [];
        (* the assertion at any frame w, by cases on the signs *)
        let s0 = Seq.mk [ mkQ w ] [ lab w (Imp (a, psi)) ] in
        let fin =
          cyc_search s0 ~basic:false
            ~basic_cuts:(fun s -> if given p <> None && FS.mem (K.tar_eq w p.id) s.ante then [ mkQ (w +/ L 0) ] else [])
            ~cuts:(fun s -> if FS.mem (K.tar_eq w p.id) s.ante then List.map (fun t -> split_k t w) (undecided s w) else [])
            ~splits:(fun _ -> List.map (fun t -> split_k t w) ts)
            ~lemmas:(fun _ -> (n, [ (uv, w) ]) :: List.filter_map (fun ((id, _), b) -> if id = p.id then Some (b, [ (uv, w) ]) else None) bases)
        in
        match fin with
        | Some d -> Some d
        | None ->
            tr "recursion %s: no proof of the assertion from the cycle" name;
            None)
    | Some _ ->
        tr "recursion %s: not a proof" name;
        None
    | None -> None

(** An assertion A -> psi of a recursive procedure F (A = &tar == F /\ <0>pre), with the
    assertions of the procedures it calls each other with ([others]): the
    variant candidates of all of them, the hinted ones (variant assertions)
    first, are the threads of [prove_recursive_terms]. *)
let prove_recursive ?(others = []) ?(through = []) name (p : Program.proc) (a : form) (pre : form) (psi : form) : D.t option =
  let hinted = List.filter_map (fun (gid, t) -> if gid = p.id then Some t else None) !hints in
  let add acc t = if List.mem t acc then acc else acc @ [ t ] in
  let cands =
    (* not from the code of a procedure with a body specification: the
       recursion does not use it *)
    let variants (q : Program.proc) = if body_given q.id <> None then [] else Plan.variants q in
    List.fold_left add [] (hinted @ variants p @ List.concat_map (fun ((q : Program.proc), _, _) -> variants q) others)
    |> List.filter (function Num _ -> false | _ -> true)
  in
  (* if they give no cycle: the parameters too, as threads that may
     decrease per path (one of them on every path) *)
  let params =
    List.fold_left add [] (List.concat_map (fun (q : Program.proc) -> List.map (fun x -> Var (x, Num 0)) q.params) (p :: List.map (fun ((q : Program.proc), _, _) -> q) others))
    |> List.filter (fun t -> not (List.mem t cands))
  in
  whole := List.map canon_f (psi :: List.map (fun (_, _, psi') -> psi') others);
  Fun.protect ~finally:(fun () -> whole := []) @@ fun () ->
  (if cands = [] then None else prove_recursive_terms ~others ~through name p a pre psi cands)
  |? fun () -> if params = [] then None else prove_recursive_terms ~others ~through name p a pre psi (cands @ params)

(** The contract of a loop record by the search for recursions: a repeat
    is a call of the procedure itself (Def. 2.2 of [1]). The
    companion is that of [prove_recursive] with chi (the invariant at the
    entry, about the fixed frame _z where the loop starts) as the
    precondition and <#>R as the postcondition; the contract
    => @_z(&tar == G /\ <0>chi -> <#>R) is its instance at _z. *)
let contract_by_recursion (r : Plan.record) : string option =
  match r.ret with
  | None -> None
  | Some ret -> (
      let z = sv Plan.zv in
      let a = conj ((Cmp (Eq, Tar, Num r.g.id) :: r.hyps) @ [ Dia (RLet (L 0), r.chi) ]) and psi = Dia (RHash, ret) in
      frame_hyps := [ (r.g.id, r.hyps) ];
      let f = Imp (a, psi) in
      prefix_name := "basic." ^ r.rname;
      (* the contracts of other records of G would summarise the frames of
         G, which the search executes instead *)
      let saved = !contracts in
      contracts := List.filter (fun c -> c.cproc <> r.g.id) saved;
      let d =
        Fun.protect
          ~finally:(fun () -> contracts := saved)
          (fun () -> prove_recursive ("loop " ^ r.rname) r.g a r.chi psi)
      in
      match d with
      | Some d when D.check d && not (D.uses_program d) -> (
          let gn = "recursion.general." ^ r.rname in
          register gn (Seq.mk [ mkQ (sv wv) ] [ lab (sv wv) f ]) (Cyclic d) [];
          match instance_at gn f z with
          | Some d when D.check d && not (D.uses_program d) ->
              let n = "contract." ^ r.rname in
              register n (Seq.mk [] [ Lab (z, f) ]) (Cyclic d) [];
              Some n
          | _ -> tr "contract %s: no instance at the start frame" r.rname; None)
      | _ -> tr "contract %s: no recursion found" r.rname; None)

(** The budget of an assertion, of a contract and of an invariant lemma
    (cyclist qda prove --steps, --timeout): steps ([Smt.step]) and seconds. *)
let steps : int option ref = ref None
let timeout : float option ref = ref None

(** A lemma was cut off by the budget: an assertion that is not proved
    after it may lack it, so its search was not complete (TIMEOUT, not
    FAILED). *)
let cut_off = ref false

(** [f ()], or [None] if it does not end within the budget. *)
let timed what f =
  try Smt.with_budget ?secs:!timeout !steps f
  with Smt.Timeout ->
    tr "%s: out of the budget" what;
    cut_off := true;
    None

let prepare_record ~by_recursion (r : Plan.record) =
  let add c =
    match c with
    | Some n -> contracts := { cname = n; cproc = r.g.id; cframe = Plan.zv; cparams = r.params; cshapes = r.shapes; cself = `Ending } :: !contracts
    | None -> ()
  in
  (* the contract is the assertion that gave R: if the search for
     recursions takes that assertion, it is proved there *)
  if not (by_recursion (Option.value r.ret_name ~default:r.rname)) then add (timed ("contract " ^ r.rname) (fun () -> contract_by_recursion r));
  loops := { r; inv_lemma = timed ("invariant " ^ r.rname) (fun () -> prove_invariant r) } :: !loops


(** The procedures called by [p] (declared ones; a repeat is a call of p
    itself, unless [repeat] is false). *)
let callees ?(repeat = true) (p : Program.proc) =
  List.concat_map
    (fun i ->
      match Program.stmt_at p i with
      | Some (Program.Call (h, _)) when Program.declared !K.prog h || List.mem_assoc h !rely_edges -> [ h ]
      | Some Program.Repeat when repeat -> [ p.id ]
      | _ -> [])
    (List.init (Program.n_of p) Fun.id)
  @ List.filter_map (fun (f, g) -> if f = p.id then Some g else None) !rely_edges

(** The procedures reachable from [fid] by calls. *)
let reachable ?repeat fid =
  let rec go seen = function
    | [] -> seen
    | h :: rest -> if List.mem h seen then go seen rest else go (h :: seen) (callees ?repeat (Program.find_proc !K.prog h) @ rest)
  in
  go [] (callees ?repeat (Program.find_proc !K.prog fid))

(** Does [f] speak about all iterations or repeated calls (a box over a
    relation with a star, as in [$*.0] chi)? A diamond over such a
    relation (some iteration reaches a state) is a contract. *)
let rec about_iterations (f : form) =
  (* any* is about all frames below, a contract (doc/strategy.md, "Frames
     below a frame"), not about the iterations *)
  let rec star = function RStar RAny -> false | RStar _ -> true | RSeq (a, b) | RAlt (a, b) -> star a || star b | _ -> false in
  match f with
  | Box (r, g) | AllB (r, _, g) -> star r || about_iterations g
  | Dia (_, g) | ExB (_, _, g) -> about_iterations g
  | Not g | At (_, g) | ExI (_, g) | AllI (_, g) -> about_iterations g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> about_iterations a || about_iterations b
  | _ -> false

(** An assertion A -> psi about a procedure F on a cycle of the call graph,
    A = &tar == F /\ <0>pre (or &tar == F, pre = true): F, A, pre, psi, and
    for each other procedure G of the cycle (G and F reach each other) the
    first assertion A' -> psi' about G, and the procedures of the cycle
    without an assertion (passed through at the calls; every cycle of
    calls must pass through a procedure with an assertion). *)
let recursive_split (f : form) =
  let shape (f : form) =
    match f with
    | Imp (a, psi) -> (
        let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
        let pres = List.filter_map (function Dia (RLet (L 0), b) -> Some b | _ -> None) (conjs a) in
        let others = List.filter (function Dia (RLet (L 0), _) | Cmp (Eq, (Tar | Num _), (Tar | Num _)) -> false | _ -> true) (conjs a) in
        (* hypotheses about the frames below: boxes *)
        let hyps = List.filter (function Box _ -> true | _ -> false) others in
        match Plan.pre_proc a with
        | Some fid when (Program.declared !K.prog fid || List.mem_assoc fid !rely_edges) && List.length hyps = List.length others ->
            frame_hyps := (fid, hyps) :: List.remove_assoc fid !frame_hyps;
            Some (fid, a, conj pres, psi)
        | _ -> None)
    | _ -> None
  in
  match shape f with
  | Some (fid, a, pre, psi)
    when List.mem fid (reachable fid)
         (* an invariant of a loop (about its iterations) is proved by
            Lemma 8.1 of [1], not as a recursion *)
         && not (about_iterations psi && not (List.mem fid (reachable ~repeat:false fid))) ->
      let p = Program.find_proc !K.prog fid in
      let group = List.filter (fun h -> h <> fid && List.mem fid (reachable h)) (reachable fid) in
      (* a procedure with a body specification is on a cycle only through
         procedures whose contracts are not proved yet: those with a proved
         contract are summarised by it *)
      let proved_contract h =
        List.exists (fun c -> c.cproc = h && not (List.exists (fun (n, _) -> c.cname = n || c.cname = "call." ^ n) !bodies_given)) !contracts
      in
      let rec reach_open seen h =
        List.exists
          (fun h' -> h' = fid || ((not (List.mem h' seen)) && (not (proved_contract h')) && reach_open (h' :: seen) h'))
          (callees (Program.find_proc !K.prog h))
      in
      if body_given fid <> None && not (reach_open [] fid) then None
      else
      let others =
        List.map
          (fun h ->
            List.find_map
              (fun (g : Parse.goal) ->
                if Plan.variant_of !K.prog g.gform <> None then None
                else match shape g.gform with Some (h', _, pre', psi') when h' = h -> Some (Program.find_proc !K.prog h, pre', psi') | _ -> None)
              !all_goals
            |? fun () ->
            (* the contract that a body specification of h gives *)
            Option.map (fun (_, b) -> (Program.find_proc !K.prog h, b.bpre, b.bpsi)) (body_given h))
          group
      in
      let through = List.filteri (fun k _ -> List.nth others k = None) group in
      (* no cycle of calls through procedures without an assertion only *)
      let rec loops_in seen h =
        List.mem h seen || List.exists (fun h' -> List.mem h' through && loops_in (h :: seen) h') (callees (Program.find_proc !K.prog h))
      in
      if List.exists (loops_in []) through then None
      else Some (p, a, pre, psi, List.filter_map Fun.id others, through)
  | _ -> None

(** The contract of a procedure F with a body specification that is on no
    cycle of calls whose contracts are open (e.g. unknown code that calls
    back procedures with proved contracts): ->R, the specification by ->L;
    each hypothesis R_j at the frame w follows with the witness w.0
    (exists-alpha-R) and a fresh frame sigma in w.(any* ) ([alpha]R) from
    the contract of G_j at sigma. *)
let by_body name (f : form) : D.t option =
  match f with
  | Imp (a, _) -> (
      match Plan.pre_proc a with
      | Some fid -> (
          match body_given fid with
          | Some (gname, _) when gname <> name ->
              let w = sv wv in
              let s = Seq.mk [ mkQ w ] [ Lab (w, f) ] in
              let go = by_contracts ~own:w in
              (* ->R on the goal, then the specification by ->L; its left
                 premise without the goal *)
              let use (s1 : Seq.t) =
                match try_ (fun () -> K.lemma s1 gname ~st:[ (wv, w) ] ~lv:[]) with
                | Some ({ prems = [ (p1, _, _) ]; _ } as a1) -> (
                    match FS.elements (FS.diff p1.ante s1.ante) with
                    | [ h ] -> (
                        match try_ (fun () -> K.imp_l p1 h) with
                        | Some a2 ->
                            let prem (p : Seq.t) =
                              let rest = FS.diff p.succ s1.succ in
                              if FS.is_empty rest || FS.equal rest p.succ then go !body_depth p
                              else
                                let p' = { p with succ = rest } in
                                Option.map (fun d -> D.rule p (K.wk p p') [ d ]) (go !body_depth p')
                            in
                            Option.map (fun d -> D.rule s1 a1 [ d ]) (all p1 a2 prem)
                        | None -> None)
                    | _ -> None)
                | _ -> None
              in
              let d = match try_ (fun () -> K.imp_r s (List.hd (FS.elements s.succ))) with Some a -> all s a use | None -> None in
              tr "by the body specification %s: %s" gname (if d = None then "no" else "proved");
              d
          | _ -> None)
      | None -> None)
  | _ -> None

(** A contract about frames of another procedure below (exists<0> e.
    [alpha](&tar == G -> ...), G not the procedure of the frame): it does
    not summarise the frame and only adds facts, also at a frame of its own
    procedure (as rangeBound in examples/qda/libraries/fold_range.qda). *)
let about_below (f : form) =
  match f with
  | Imp (a, (ExB (RLet (L 0), _, Box (_, Imp (ga, c))) | Box (_, Imp (ga, c)))) -> (
      ignore c;
      match (Plan.pre_proc a, Plan.pre_proc ga) with Some p, Some g -> p <> g | _ -> false)
  | _ -> false

let prove_assertion ?(variant = false) name (f : form) : D.t option * D.t option =
  prefix_name := "basic." ^ name;
  let w = sv wv in
  let s = Seq.mk [ mkQ w ] [ Lab (w, f) ] in
  let general =
    match
      (* a variant assertion is about one iteration or call: no recursion *)
      (match if variant then None else recursive_split f with
       | Some (p, a, pre, psi, others, through) -> ( match prove_recursive ~others ~through name p a pre psi with Some d -> Some d | None -> search !max_depth [] s)
       | None -> search !max_depth [] s)
      |? fun () -> if variant then None else by_body name f
    with
    | Some d when D.check d && not (D.uses_program d) ->
        register name s (Cyclic d) [];
        (match body_spec_of f with Some b -> bodies_given := !bodies_given @ [ (name, b) ] | None -> ());
        (match f with
        | Imp (a, _) -> (
            match Plan.pre_proc a with
            | Some fid -> (
                (* the contract => @w f, usable at frames not known to be reached *)
                match instance_at name f (sv wv) with
                | Some d when D.check d && not (D.uses_program d) ->
                    let cn = "call." ^ name in
                    register cn (Seq.mk [] [ Lab (sv wv, f) ]) (Cyclic d) [];
                    contracts := !contracts @ [ { cname = cn; cproc = fid; cframe = wv; cparams = []; cshapes = []; cself = (if variant || about_below f then `Always else `No) } ]
                | _ -> contracts := !contracts @ [ { cname = name; cproc = fid; cframe = wv; cparams = []; cshapes = []; cself = (if variant || about_below f then `Always else `No) } ])
            | None -> ())
        | _ -> ());
        Some d
    | _ -> None
  in
  let root =
    match (if general <> None then root_instance name f else (prefix_name := "basic." ^ name ^ ".root"; search !max_depth [] (Seq.mk [] [ Lab (eps, f) ]))) with
    | Some d when D.check d && not (D.uses_program d) ->
        register (name ^ ".root") (Seq.mk [] [ Lab (eps, f) ]) (Cyclic d) [];
        Some d
    | _ -> None
  in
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
          contracts := !contracts @ [ { cname; cproc = fid; cframe = wv; cparams = []; cshapes = []; cself = (if about_below f then `Always else `No) } ]
      | None -> ())
  | _ -> ()

(** The result of an assertion. *)
type outcome = Proved of D.t | Failed | Timed_out

(** The work in the order of the call graph: the loop lemmas of a procedure
    and the assertions about it after those of the procedures it calls.
    [report] gets each assertion with its outcome (the derivation for the
    root, if proved). *)

(** What an assertion cost: its time, steps and solver units, and the
    bounds of the search it hit (option, times). *)
type cost = { time : float; steps : int; rlimit : int; hit : (string * int) list }

let run (recs : Plan.record list) (goals : Parse.goal list) ~(report : Parse.goal -> outcome -> cost -> unit) =
  (* the cost of an assertion: its proof and the lemmas of the loop records
     it gave (proved before it) *)
  let rec_cost = Hashtbl.create 8 in
  let measure f =
    Hashtbl.reset Smt.hits;
    let t0 = Unix.gettimeofday () and s0 = !Smt.steps_count and r0 = !Smt.rlimit_used in
    let x = f () in
    (x, { time = Unix.gettimeofday () -. t0; steps = !Smt.steps_count - s0; rlimit = !Smt.rlimit_used - r0; hit = List.of_seq (Hashtbl.to_seq Smt.hits) })
  in
  let add a b =
    let hit = List.fold_left (fun acc (k, n) -> (k, n + Option.value ~default:0 (List.assoc_opt k acc)) :: List.remove_assoc k acc) a.hit b.hit in
    { time = a.time +. b.time; steps = a.steps + b.steps; rlimit = a.rlimit + b.rlimit; hit }
  in
  (* the call graph through unknown code, from the body specifications *)
  rely_edges :=
    List.concat_map
      (fun (g : Parse.goal) -> match body_spec_of g.gform with Some b -> List.map (fun r -> (b.bproc, r.rg)) b.brelies | None -> [])
      goals;
  let lvl = level_of () in
  let assumed, goals = List.partition (fun (g : Parse.goal) -> g.gassume) goals in
  List.iter (fun (g : Parse.goal) -> assume_assertion g.gname g.gform) assumed;
  all_goals := goals;
  assumed_goals := assumed;
  hints := Plan.variant_hints !K.prog goals;
  let is_variant (g : Parse.goal) = Plan.variant_of !K.prog g.gform <> None in
  (* a body specification is proved before the other assertions about the
     procedures on a cycle with its procedure: they use it *)
  let specified = List.filter_map (fun (g : Parse.goal) -> Option.map (fun b -> b.bproc) (body_spec_of g.gform)) goals in
  let on_cycle_with f h = h = f || (List.mem h (reachable f) && List.mem f (reachable h)) in
  let goal_level (g : Parse.goal) =
    match g.gform with
    | Imp (a, _) -> (
        match Plan.pre_proc a with
        | Some f when Program.declared !K.prog f || List.mem_assoc f !rely_edges ->
            let l = lvl (Program.find_proc !K.prog f) in
            (* the assertions about a procedure with a body specification
               on a cycle last: they may need no recursion once the others
               are proved *)
            let on_cycle = List.exists (fun h -> h <> f && List.mem f (reachable h)) (reachable f) in
            if body_spec_of g.gform <> None then (0, l)
            else if List.mem_assoc f !rely_edges && on_cycle then (2, l)
            else if List.exists (on_cycle_with f) specified then (1, l)
            else (0, l)
        | _ -> (3, (0, 0)))
    | _ -> (3, (0, 0))
  in
  (* an invariant of the frames of the iterations (Plan.record.frame)
     follows from the contracts of its procedure: its record comes after
     the other assertions of the procedure, and the assertion it comes from
     after it *)
  let frame_rec (g : Parse.goal) = List.exists (fun (r : Plan.record) -> r.frame && r.rname = g.gname) recs in
  let items =
    List.map (fun (r : Plan.record) -> (((0, lvl r.g), if r.frame then 2 else 0), `Rec r)) recs
    @ List.map (fun g -> ((goal_level g, if is_variant g then -1 else if frame_rec g then 3 else 1), `Goal g)) goals
  in
  List.iter
    (fun (_, it) ->
      match it with
      | `Rec r ->
          (* the record's assertion, if the search for recursions takes it *)
          let by_recursion n = List.exists (fun (g : Parse.goal) -> g.gname = n && recursive_split g.gform <> None) goals in
          let (), c = measure (fun () -> prepare_record ~by_recursion r) in
          Hashtbl.replace rec_cost r.Plan.rname (match Hashtbl.find_opt rec_cost r.Plan.rname with Some c0 -> add c0 c | None -> c)
      | `Goal (g : Parse.goal) ->
          let outcome, c =
            measure (fun () ->
                match Smt.with_budget ?secs:!timeout !steps (fun () -> snd (prove_assertion ~variant:(is_variant g) g.gname g.gform)) with
                | Some d -> Proved d
                | None -> if !cut_off then Timed_out else Failed
                | exception Smt.Timeout -> Timed_out)
          in
          report g outcome (match Hashtbl.find_opt rec_cost g.gname with Some c0 -> add c0 c | None -> c))
    (List.stable_sort (fun (a, _) (b, _) -> compare a b) items)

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
