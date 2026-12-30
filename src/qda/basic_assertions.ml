(* Basic dependent assertions: the questions about the program (see
   basic_assertions.mli). *)

open Ast
open Proof_helpers
module K = Derived
module D = Deriv
module FS = Seq.FS

let tr fmt = trace_as "basic" fmt

(** The results by the text of the sequent: the lemma, or not proved. *)
let cache : (string, string option) Hashtbl.t = Hashtbl.create 64

let ctr = ref 0

let new_name label =
  incr ctr;
  Printf.sprintf "basic%s%s.%d"
    (if !Symex_prover.assertion = "" then "" else "." ^ !Symex_prover.assertion)
    label !ctr

(* statistics (cyclist qda prove --stats); alpha: not in the cache, but seen
   with other names of states *)
let hits = ref 0
let misses = ref 0
let alpha = ref 0
let failed = ref 0
let symex_time = ref 0.0
let alpha_seen : (string, unit) Hashtbl.t = Hashtbl.create 64

let erase_states (s : string) =
  (* the sequent text with the names of state variables (_x, _x0, r12, ...) erased *)
  Str.global_replace (Str.regexp "\\(_[a-z][a-z0-9]*\\|\\br[0-9]+\\)") "_" s

(* the counters, read and added (cyclist qda prove --jobs: those of the
   jobs) *)
let counters () = (!hits, !misses, !alpha, !failed, !symex_time)

let add_counters (h, m, a, f, t) =
  hits := !hits + h;
  misses := !misses + m;
  alpha := !alpha + a;
  failed := !failed + f;
  symex_time := !symex_time +. t

let statistics () =
  Printf.sprintf
    "basic dependent assertions: %d cache hits, %d misses (%d of them \
     alpha-repeats), %d not proved; symex %.1f s"
    !hits !misses !alpha !failed !symex_time

(** The formulas that matter for the succedent: rigid formulas, hypotheses,
    labeled formulas, and Q(x) and the memberships (but those of a star) for the
    states whose base occurs elsewhere. *)
let relevant (s : Seq.t) =
  let bases_of f = List.map (fun (t : st) -> t.base) (st_occ_sf f) in
  let others =
    FS.filter (fun f -> not (isQ f)) s.ante
    |> FS.filter (function Mem _ -> false | _ -> true)
  in
  let bases =
    List.concat_map bases_of (FS.elements s.succ @ FS.elements others)
  in
  let bases = Eps :: bases in
  (* and the bases that a membership t1 in t2.r (r not a star) with t1
     relevant leads to: where t1 is (a membership whose t1 occurs nowhere
     else is left out, as a state that only the search introduced) *)
  let links =
    FS.fold
      (fun f acc ->
        match f with
        | Mem (t1, t2, r) when match r with RStar _ -> false | _ -> true ->
            (t1.base, t2.base) :: acc
        | _ -> acc)
      s.ante []
  in
  let rec close bs =
    let bs' =
      List.fold_left
        (fun bs (a, b) ->
          if List.mem a bs && not (List.mem b bs) then b :: bs else bs)
        bs links
    in
    if List.length bs' = List.length bs then bs else close bs'
  in
  let bases = close bases in
  let keep f =
    match f with
    (* a state x in t.(any* ) of a goal: the frames below t, split by
       Symex_prover (doc/qda/strategy.md, "Frames below a frame") *)
    | Mem (t1, t2, r)
      when t1.path = []
           && (match r with RStar _ | RSeq _ -> true | _ -> false)
           && FS.exists
                (fun g ->
                  List.exists (fun (x : st) -> x.base = t1.base) (st_occ_sf g))
                s.succ ->
        List.mem t2.base bases
    | Mem (t1, t2, r) -> (
        match r with
        | RStar _ -> false
        | _ -> List.mem t1.base bases && List.mem t2.base bases)
    | _ when isQ f -> (
        match destQ f with Some t -> List.mem t.base bases | None -> false)
    | _ -> true
  in
  Seq.mk (List.filter keep (Seq.ante s)) (Seq.succ s)

(** The frames with known procedure, from the facts \@x tar = F (also inside
    conjunctions), and the frames of calls in them. An extern procedure (unknown
    code) with a contract (an assumption) has frames like a declared one. *)
let frame_facts contracts (s : Seq.t) : (st * Program.proc) list =
  let prog = !K.prog in
  FS.fold
    (fun f acc ->
      if is_rigid_sf f then
        List.filter_map
          (function
            | Lab (_, (Cmp (Eq, Num n, LocTar x) | Cmp (Eq, LocTar x, Num n)))
              when Program.declared prog n
                   || List.exists
                        (fun (c : Lemmas.contract) -> c.cproc = Some n)
                        contracts ->
                Some (x, Program.find_proc prog n)
            | _ -> None)
          (split_conj f)
        @ acc
      else acc)
    s.ante []
  |> List.sort_uniq compare

(** The lemma => \@_y forall[any*] r. \@r psi[r/z] of a contract => \@z psi (psi
    may mention z, as \@z.0 for the entry): by forall-R with a fresh _r in
    _y.any*, whose premise closes by the contract with z := _r. Symbolic
    execution instantiates it at the frames of the procedure that it reaches. *)
let star_lemma (c : Lemmas.contract) =
  let name = c.cname ^ "@any*" in
  if Lemmas.find name <> None then Some name
  else
    match K.find_lemma c.cname with
    | Some l when FS.is_empty l.lseq.ante -> (
        match FS.elements l.lseq.succ with
        | [ (Lab ({ base = SV z; path = [] }, _) as d) ] when z = Lemmas.wv -> (
            let body =
              match
                FS.elements
                  (Seq.subst ~st:[ (z, sv "_s") ] (Seq.mk [] [ d ])).succ
              with
              | [ Lab (_, b) ] -> At (sv "_s", b)
              | _ -> Tru
            in
            let goal = K.lab (sv "_y") (AllB (RStar RAny, "_s", body)) in
            let seq = Seq.mk [] [ goal ] in
            match try_ (fun () -> K.binder_r ~fresh:"_r" seq goal) with
            | Some ({ prems = [ (p, _, _) ]; _ } as a) -> (
                match
                  try_ (fun () -> D.lemma p c.cname ~st:[ (z, sv "_r") ] ~lv:[])
                with
                | Some dl ->
                    let dd = D.rule seq a [ dl ] in
                    if Lemmas.register_cyclic name dd then Some name
                    else (
                      tr "star_lemma %s: check fails" c.cname;
                      None)
                | None ->
                    tr "star_lemma %s: not an instance: %s" c.cname
                      (Seq.to_string p);
                    None)
            | _ ->
                tr "star_lemma %s: forall-R fails" c.cname;
                None)
        | _ -> None)
    | _ -> None

(** The hypotheses for a leaf, at each frame x the sequent knows (@x &tar == F):
    the contracts of F at x itself (as cself allows), and those of the
    procedures called inside F as one forall[any*] hypothesis at x each
    ([star_lemma]), which symbolic execution instantiates at their frames
    (Symex_prover.box_instances). *)
let hyp_instances contracts (s : Seq.t) =
  List.concat_map
    (fun (x, (p : Program.proc)) ->
      let inside = Plan.called_inside !K.prog p in
      List.filter_map
        (fun (c : Lemmas.contract) ->
          if (c.cproc = Some p.id || c.cproc = None) && c.cself then
            Some (c.cname, [ (Lemmas.wv, x) ])
          else None)
        contracts
      @ List.filter_map
          (fun (c : Lemmas.contract) ->
            match c.cproc with
            | Some q when List.mem q inside ->
                Option.map (fun n -> (n, [ ("_y", x) ])) (star_lemma c)
            | _ -> None)
          contracts)
    (frame_facts contracts s)

(** A hypothesis n[eta] whose lemma is => \@z psi, with eta(z) = b.w for a state
    variable b and a word w, but Q(b.w) not in [s]: subst needs Q(b.w), which
    only symbolic execution may show. Instead the derived lemma => \@_y [w]
    psi[_y.w/z] (by [w]R, whose premise Q(_y.w) => \@_y.w psi[_y.w/z] closes by
    the lemma) is used with _y := b; symbolic execution instantiates the box
    once b.w is known. *)
let boxed_hyp (s : Seq.t) ((n, eta) as h) =
  match K.find_lemma n with
  | Some l when FS.is_empty l.lseq.ante -> (
      match FS.elements l.lseq.succ with
      | [ (Lab ({ base = SV z; path = [] }, _) as d) ] -> (
          match List.assoc_opt z eta with
          | Some ({ base = SV b; path = w } : st)
            when w <> [] && not (Seq.hasQ s (st_append (sv b) w)) ->
              let y = "_y" in
              let name =
                n ^ "@" ^ String.concat "." (List.map string_of_letter w)
              in
              let ok =
                Lemmas.find name <> None
                ||
                let yw = st_append (sv y) w in
                let inner =
                  match
                    FS.elements
                      (Seq.subst ~st:[ (z, yw) ] (Seq.mk [] [ d ])).succ
                  with
                  | [ Lab (_, psi) ] -> Some psi
                  | _ -> None
                in
                match inner with
                | None -> false
                | Some psi -> (
                    let rel =
                      List.fold_left
                        (fun acc a ->
                          if acc = REps then RLet a else RSeq (acc, RLet a))
                        REps w
                    in
                    let goal = K.lab (sv y) (Box (rel, psi)) in
                    let seq = Seq.mk [] [ goal ] in
                    match try_ (fun () -> K.binder_r seq goal) with
                    | Some ({ prems = [ (p, _, _) ]; _ } as a) -> (
                        match
                          try_ (fun () -> D.lemma p n ~st:[ (z, yw) ] ~lv:[])
                        with
                        | Some dl ->
                            let dd = D.rule seq a [ dl ] in
                            Lemmas.register_cyclic name dd
                        | None -> false)
                    | _ -> false)
              in
              if ok then (name, (y, sv b) :: List.remove_assoc z eta) else h
          | _ -> h)
      | _ -> h)
  | _ -> h

(** Close the sequent by a basic dependent assertion: weaken it to the relevant
    formulas (and to [focus] in the succedent), add the hypotheses, prove the
    result by symbolic execution and apply it. *)
let rec prove ?focus ?(label = "") ?hyps ?(no_reentry = []) (s : Seq.t) :
    D.t option =
  Smt.step ();
  let s1 = match focus with Some fs -> Seq.mk (Seq.ante s) fs | None -> s in
  let s1 = relevant s1 in
  let wk_step k =
    if Seq.equal s1 s then k s
    else
      match try_ (fun () -> K.wk s s1) with
      | Some a -> Option.map (fun d -> D.rule s a [ d ]) (k s1)
      | None -> None
  in
  let hyps =
    List.map (boxed_hyp s1)
      (hyp_instances
         (match hyps with Some cs -> cs | None -> Lemmas.contracts ())
         s1)
  in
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
              List.filter_map
                (fun (x, (t : st)) ->
                  match t with
                  | { base = SV _; path = [] } -> None
                  | _ -> if List.mem x vars then Some (mkQ t) else None)
                eta
            in
            (FS.elements (Seq.subst ~st:eta l.lseq).ante |> List.filter isQ)
            @ subst_qs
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
        match prove ~hyps:[] ~no_reentry ~focus:[ q ] ~label:".state" p1 with
        | Some d1 -> Some (p2, fun d2 -> D.rule s a [ d1; d2 ])
        | None -> None)
    | _ -> None
  in
  if !trace && hyps <> [] then
    tr "hypotheses: %s"
      (String.concat ", "
         (List.map
            (fun (n, e) ->
              n ^ "["
              ^ String.concat ","
                  (List.map (fun (x, t) -> x ^ ":=" ^ string_of_st t) e)
              ^ "]")
            hyps));
  wk_step (fun s1 ->
      with_qs (missing_qs s1) s1 @@ fun s1 ->
      Lemmas.add_hypotheses s1 hyps (fun s2 ->
          (* with the axioms in effect: a lemma proved with one is not
             used by a proof that does not name it *)
          let key =
            (match no_reentry with
              | [] -> ""
              | ids ->
                  "[no re-entry "
                  ^ String.concat "," (List.map string_of_int ids)
                  ^ "] ")
            ^ (match !Smt.axiom_names with
              | [] -> ""
              | ns -> "[axioms " ^ String.concat "," ns ^ "] ")
            ^ Seq.to_string s2
          in
          let name =
            match Hashtbl.find_opt cache key with
            | Some r ->
                incr hits;
                r
            | None ->
                tr "basic dependent assertion: %s" key;
                incr misses;
                let ek = erase_states key in
                if Hashtbl.mem alpha_seen ek then incr alpha
                else Hashtbl.replace alpha_seen ek ();
                let t0 = Unix.gettimeofday () in
                let sr = Symex_prover.prove ~no_reentry s2 in
                symex_time := !symex_time +. (Unix.gettimeofday () -. t0);
                if sr = None then incr failed;
                let r =
                  match sr with
                  | Some d when D.check d ->
                      let n = new_name label in
                      Lemmas.register ~hyps n s2 (Basic d);
                      tr "  proved as %s" n;
                      Some n
                  | _ ->
                      tr "  not proved";
                      None
                in
                Hashtbl.replace cache key r;
                r
          in
          match name with
          | Some n -> (
              match try_ (fun () -> K.lemma s2 n ~st:[] ~lv:[]) with
              | Some ([], mk) -> Some (mk [])
              | _ -> None)
          | None -> None))

(** A basic dependent assertion [seq] proved as a lemma, by its name: the lemma
    at the leaf of the derivation of [prove] if that is a chain (weakened, or
    with hypotheses), otherwise the derivation itself, registered as a lemma. *)
let prove_named ?hyps ?no_reentry ~label seq =
  match prove ?hyps ?no_reentry ~label seq with
  | Some d -> (
      let rec leaf (d : D.t) =
        match d.step with
        | D.Rule ({ kind = K.Lemma n; _ }, []) -> Some n
        | D.Rule (_, [ k ]) -> leaf k
        | _ -> None
      in
      match leaf d with
      | Some n -> Some n
      | None when D.check d ->
          (* not a chain (e.g. Q(x) cut in for a hypothesis) *)
          let n = new_name label in
          Lemmas.register n seq (Basic d);
          tr "  proved as %s" n;
          Some n
      | None -> None)
  | None -> None

(* The retry without contracts is for the body of a call that a contract
   hides; the later iterations of a loop or recursion are not entered there,
   as unrolling them ends only if the branches decide their number. *)
let ask ?hyps ?(no_reentry = []) (s : Seq.t) =
  prove ?hyps ~no_reentry s |? fun () ->
  let looping =
    List.filter_map
      (fun (p : Program.proc) ->
        if Plan.recursive !K.prog p then Some p.id else None)
      !K.prog.procs
  in
  prove ~hyps:[] ~no_reentry:(List.sort_uniq compare (looping @ no_reentry)) s

(** Q(x): by the states below, or else asked. *)
let known_state ?hyps (x : st) (s : Seq.t) k =
  if Seq.hasQ s x then k s
  else
    match
      List.find_opt
        (fun (t : st) ->
          t.base = x.base && Modal_prover.is_prefix x.path t.path)
        (Modal_prover.known s)
    with
    | Some t -> all s (K.prefix s t x) k
    | None ->
        cut_with s (mkQ x)
          ~first:(fun p -> prove ?hyps ~focus:[ mkQ x ] ~label:".state" p)
          k

(** The theory of values: for logic without the program. *)
let values : Modal_prover.theory =
  {
    owns = (fun _ -> false);
    add = (fun _ s k -> k s);
    prove = Symex_prover.at_known_states;
    modal = false;
  }

(** A sequent without iterations is one question for each part of the goal (/\):
    A -> B is opened, as A says which contracts matter, and exists<w> gets the
    state named by w. All else is left to [Symex_prover]. It is asked with the
    contracts, or else without them: a contract hides the body, where the goal
    may be. *)
let rec question ?hyps (s : Seq.t) : D.t option =
  match Seq.succ s with
  | [ (Lab (x, Imp _) as f) ] ->
      step_by s
        (fun s -> K.imp_r s f)
        (fun s -> antecedent x s (question ?hyps))
  | [ (Lab (_, (And _ | Iff _)) as f) ] when not (is_rigid_sf f) ->
      all s (K.prop_r s f) (question ?hyps)
  | [ (Lab (t, ExB (r, _, _)) as f) ] when (not (isQ f)) && K.word_of r <> None
    ->
      let u = st_append t (Option.get (K.word_of r)) in
      known_state ?hyps u s (fun s ->
          step_by s (fun s -> K.witness_r s f u) (question ?hyps))
      |? fun () -> ask ?hyps s
  | _ -> by_axiom s |? fun () -> ask ?hyps s
