(* Tests of the kernel (src/qda/kernel.ml): the schemas of the derived rules
   are checked, and unsound schemas, derivations and instances are
   rejected. Run with "dune test". *)

open Qda
open Ast
module K = Kernel
module D = Derived
module FS = Seq.FS

let failures = ref 0

let report ok what msg =
  Printf.printf "%s  %s%s\n"
    (if ok then "ok  " else "FAIL")
    what
    (if msg = "" then "" else ": " ^ msg);
  if not ok then incr failures

(* a warning (as an error of Z3) fails the tests, as in the suite
   (--fatal-warnings) *)
let () =
  Warn.fatal := true;
  Warn.abort :=
    fun () ->
      report false "a warning (fatal in the tests)" "";
      exit 1

let accepts what f =
  match f () with
  | _ -> report true what ""
  | exception K.Inapplicable m -> report false what m

let rejects what f =
  match f () with
  | _ -> report false what "accepted"
  | exception K.Inapplicable m -> report true what ("rejected (" ^ m ^ ")")
  | exception Deriv.Mismatch m -> report true what ("rejected (" ^ m ^ ")")

let x = sv "x"
let y = sv "y"
let a = Lab (eps, Cmp (Le, LV "k", Num 0)) (* a rigid formula *)
let b = Lab (eps, Cmp (Le, LV "k", Num 1))
let px = Lab (x, Cmp (Le, Var ("i", Num 0), Num 0)) (* @x i <= 0 *)

let () =
  accepts "every derived rule of fixed shape has a checked schema" (fun () ->
      ignore (D.check_fixed ()));

  (* the lemma rule: a conclusion of the lemma that is in Gamma but not in
     Delta still gives a premise (the conclusion itself); before, this
     premise was dropped and the sequent closed *)
  K.assume_lemma "L" (Seq.mk [] [ a ]);
  let s = Seq.mk [ a ] [ b ] in
  accepts "lemma rule with its conclusion in Gamma" (fun () ->
      match D.lemma s "L" ~st:[] ~lv:[] with
      | [ p ], _ when Seq.equal p s -> ()
      | _ -> K.fail "the premise is not the conclusion");
  rejects "the lemma closes only its own sequent" (fun () ->
      K.lemma (Seq.mk [ b ] [ a ]) "L");
  accepts "an instance of the lemma by wk (Deriv.lemma)" (fun () ->
      ignore (Deriv.lemma (Seq.mk [ b ] [ a; b ]) "L" ~st:[] ~lv:[]));
  rejects "the old lemma rule (no premise) as a schema without premises"
    (fun () ->
      let d = K.meta_sf "?D0" in
      K.make_schema "bad lemma" ~conc:(Seq.mk [ d ] []) ~prems:[]
        (D.cut_ d
           (D.leaf (Seq.mk [ d ] [ d ]))
           (fun _ -> K.POpen 0)
           (Seq.mk [ d ] [])));
  rejects "the old lemma rule as a leaf closed by the lemma" (fun () ->
      let d = K.meta_sf "?D0" in
      let sc =
        K.make_schema "bad lemma" ~conc:(Seq.mk [ d ] []) ~prems:[] K.PLeaf
      in
      let e = { K.no_inst with i_sf = [ ("?D0", a) ] } in
      K.apply sc e s [ K.lemma (Seq.mk [] [ a ]) "L" ]);
  (* by: while an assertion is proved, only lemmas that rest on what it names
     are applied; a lemma rests on the assumptions and assertions its proof
     uses (Lb on La), the proof of an assertion on itself *)
  K.assume_lemma "La" (Seq.mk [] [ a ]);
  let sb = Seq.mk [ b ] [ a; b ] in
  let proving g using f =
    K.proving := Some (g, using);
    Fun.protect ~finally:(fun () -> K.proving := None) f
  in
  Deriv.register_lemma "Lb" (Deriv.lemma sb "La" ~st:[] ~lv:[]);
  rejects "by: a lemma that the assertion does not name" (fun () ->
      proving "g" [] (fun () -> K.lemma (Seq.mk [] [ a ]) "La"));
  accepts "by: a lemma that the assertion names" (fun () ->
      ignore (proving "g" [ "La" ] (fun () -> K.lemma (Seq.mk [] [ a ]) "La")));
  rejects "by: a lemma whose proof uses one that the assertion does not name"
    (fun () -> proving "g" [ "Lb" ] (fun () -> K.lemma sb "Lb"));
  accepts "by: a lemma whose proof uses only what the assertion names"
    (fun () -> ignore (proving "g" [ "La" ] (fun () -> K.lemma sb "Lb")));
  let d = Deriv.lemma sb "La" ~st:[] ~lv:[] in
  rejects "by: the proof of an assertion that uses what it does not name"
    (fun () -> proving "h" [] (fun () -> Deriv.register_lemma ~root:true "h" d));
  rejects "by: the proof of another assertion than the one being proved"
    (fun () ->
      proving "g" [ "La" ] (fun () -> Deriv.register_lemma ~root:true "h" d));
  accepts "by: the proof of an assertion rests on itself" (fun () ->
      proving "g" [ "La" ] (fun () -> Deriv.register_lemma ~root:true "g" d);
      match K.find_lemma "g" with
      | Some l when l.lrests = [ "g" ] -> ()
      | _ -> K.fail "g does not rest on itself only");

  (* derivations of schemas *)
  (* Q-var holds for a variable only: in a schema, on an eigenvariable of a
     rule above it, which every instance maps to a fresh variable (else
     => Q(?s) would give Q(eps.0.3)) *)
  rejects "a schema with Q-var on a schema variable that is no eigenvariable"
    (fun () ->
      let conc = Seq.mk [] [ mkQ (sv "?s") ] in
      let a = K.q_var conc "?s" in
      let p = match a.prems with [ (p, _, _) ] -> p | _ -> K.fail "Q-var" in
      ignore
        (K.make_schema "q_any" ~conc ~prems:[]
           (K.PRule (a, [ K.PRule (K.id p, []) ]))));
  rejects "a rule applied to another node" (fun () ->
      let c = Seq.mk [ a ] [] in
      K.make_schema "bad" ~conc:c ~prems:[]
        (K.PRule (K.id (Seq.mk [ a ] [ a ]), [])));
  rejects "an open leaf that is not a premise (\\/L with one premise)"
    (fun () ->
      let t = sv "?t" and p = Meta ("?P", [], []) and q = Meta ("?Q", [], []) in
      let f = K.lab t (Or (p, q)) and n = K.lab t (Not p) in
      let pa = Seq.mk [ K.lab t p ] [] in
      K.make_schema "bad \\/L" ~conc:(Seq.mk [ f ] []) ~prems:[ pa ]
        (D.unf f
           (D.impl (D.defn f)
              (D.unf n (D.impr (D.defn n) (D.prem 0 pa)))
              (fun _ -> K.POpen 0))
           (Seq.mk [ f ] [])));
  (* \\/ and -> with one premise, if a part is known *)
  let i = Cmp (Le, Var ("i", Num 0), Num 0)
  and j = Cmp (Le, Var ("j", Num 0), Num 0) in
  let one_case what side f ~ante ~succ rest =
    let s =
      match side with
      | `L -> Seq.mk (K.lab x f :: ante) succ
      | `R -> Seq.mk ante (K.lab x f :: succ)
    in
    accepts what (fun () ->
        match D.known s side (K.lab x f) with
        | Some ({ prems = [ _ ]; _ }, r) when r = rest -> ()
        | _ -> failwith "no rule, or another one")
  in
  let a = K.lab x i and b = K.lab x j in
  one_case "A -> B with A" `L (Imp (i, j)) ~ante:[ a ] ~succ:[] (Some (`L, b));
  one_case "A -> B with not B" `L
    (Imp (i, j))
    ~ante:[] ~succ:[ b ]
    (Some (`R, a));
  one_case "A -> B with not A: dropped" `L
    (Imp (i, j))
    ~ante:[] ~succ:[ a ] None;
  one_case "A \\/ B with not A" `L
    (Or (i, j))
    ~ante:[] ~succ:[ a ]
    (Some (`L, b));
  one_case "A \\/ B with not B" `L
    (Or (i, j))
    ~ante:[] ~succ:[ b ]
    (Some (`L, a));
  one_case "A \\/ B with B: dropped" `L (Or (i, j)) ~ante:[ b ] ~succ:[] None;
  one_case "A /\\ B to prove, with A" `R
    (And (i, j))
    ~ante:[ a ] ~succ:[]
    (Some (`R, b));
  one_case "A /\\ B to prove, with B" `R
    (And (i, j))
    ~ante:[ b ] ~succ:[]
    (Some (`R, a));
  rejects "a derived rule inside a schema" (fun () ->
      let s =
        Seq.mk
          [
            Lab
              ( x,
                Or
                  ( Cmp (Le, Var ("i", Num 0), Num 0),
                    Cmp (Le, Var ("j", Num 0), Num 0) ) );
          ]
          []
      in
      let app = D.prop_l s (List.hd (Seq.ante s)) in
      K.make_schema "nested" ~conc:s
        ~prems:(List.map (fun (p, _, _) -> p) app.prems)
        (K.PRule (app, [ K.POpen 0; K.POpen 1 ])));
  rejects "subst inside a schema" (fun () ->
      let p = Seq.mk [ Lab (sv "?u", Meta ("?P", [], [])) ] [] in
      let c = Seq.subst ~st:[ ("?u", sv "?v") ] p in
      K.make_schema "subst" ~conc:c ~prems:[ p ]
        (K.PRule (K.subst c p ~st:[ ("?u", sv "?v") ] ~lv:[], [ K.POpen 0 ])));

  (* instances *)
  let box =
    Lab (x, Box (RStar (RLet Dollar), Cmp (Le, Var ("i", Num 0), Num 0)))
  in
  let s_box = Seq.mk [ Lab (y, Tru); Seq.true_sf ] [ box ] in
  let s_box = Seq.add_ante [ px ] s_box in
  let sc_box = D.binder_r_schema "[alpha]R" (RStar (RLet Dollar)) in
  let e_box r =
    {
      K.no_inst with
      i_st = [ ("?t", x); ("?r", r) ];
      i_rl = [ ("?R", RStar (RLet Dollar)) ];
      i_fm = [ ("?P", ([], [], Cmp (Le, Var ("i", Num 0), Num 0))) ];
    }
  in
  accepts "[alpha]R with a fresh eigenvariable" (fun () ->
      K.apply sc_box (e_box (sv "z")) s_box []);
  rejects "[alpha]R with an eigenvariable that is not fresh" (fun () ->
      K.apply sc_box (e_box x) s_box []);
  rejects "[alpha]R with an eigenvariable instantiated by a state term"
    (fun () -> K.apply sc_box (e_box (x +/ L 0)) s_box []);
  let all = Lab (x, AllI ("_b0", Cmp (Le, LV "_b0", Var ("i", Num 0)))) in
  let s_all = Seq.mk [ all ] [] in
  let e_all t =
    {
      K.no_inst with
      i_st = [ ("?t", x) ];
      i_lv = [ ("?n", t) ];
      i_fm = [ ("?P", ([], [ "_b0" ], Cmp (Le, LV "_b0", Var ("i", Num 0)))) ];
    }
  in
  accepts "forall-k-L with a rigid witness" (fun () ->
      K.apply (D.forall_k_l_schema ()) (e_all (Loc (x, "j", Num 0))) s_all []);
  rejects "forall-k-L with a witness that is not rigid" (fun () ->
      K.apply (D.forall_k_l_schema ()) (e_all (Var ("j", Num 0))) s_all []);
  rejects "/\\L in a sequent without the conjunction" (fun () ->
      K.apply (D.prop_schema "/\\L")
        (D.inst_pq x
           (Cmp (Le, Var ("i", Num 0), Num 0))
           (Cmp (Le, Var ("j", Num 0), Num 0)))
        (Seq.mk [ px ] []) []);
  rejects "an instance whose values contain schema names" (fun () ->
      K.apply (D.prop_schema "!R")
        (D.inst_pq (sv "?u") (Cmp (Le, Var ("i", Num 0), Num 0)) Tru)
        (Seq.mk [] [ Lab (sv "u", Not (Cmp (Le, Var ("i", Num 0), Num 0))) ])
        []);

  (* derivations *)
  rejects "a derivation node with an application of another sequent" (fun () ->
      Deriv.rule (Seq.mk [ b ] [ a ]) (K.id (Seq.mk [ a ] [ a ])) []);
  rejects "registering a lemma without a proof" (fun () ->
      Deriv.register_lemma "M" (Deriv.open_ (Seq.mk [] [ a ])));

  (* extern procedures: F calls the extern U and then G; G assigns its
     parameter. The procedures are numbered F = 1, G = 2 (fn), U = 3
     (extern). *)
  K.prog :=
    Parse.parse_program_string
      "extern U(x, y)\n\
       fn F(a, r)\n\
      \  0 call U(a, ref r)\n\
      \  1 call G(ref r)\n\
       fn G(p)\n\
      \  0 p = 5\n\
       fn H(i)\n\
      \  0 if i <= 0 return\n\
      \  1 i = i - 1\n\
      \  $ repeat\n";
  report
    (!K.prog.names = [ ("F", 1); ("G", 2); ("H", 3); ("U", 4) ])
    "procedures are numbered in order" "";
  let t = sv "t" in
  let t0 = t +/ L 0 and t1 = t +/ L 1 in
  (* the return state of the frame t.0 of U is t.0.# (n_U is not known) *)
  let ret0 = t0 +/ Hash in
  let base =
    [
      K.tar_eq t 1;
      K.tar_eq t0 4;
      K.tar_eq t1 2;
      mkQ t0;
      mkQ ret0;
      mkQ t1;
      mkQ (t1 +/ L 0);
      mkQ (t1 +/ L 0 +/ L 0);
    ]
  in
  let s_pos = Seq.mk base [] in
  let check what expected got =
    report (got = expected) what
      (match got with
      | Some d -> "got " ^ string_of_des d
      | None -> "got nothing")
  in
  check
    "a parameter of an extern procedure at its entry is the argument (re-param)"
    (Some (DAt (t0, "a")))
    (K.keep_repl s_pos (t0 +/ L 0) "x");
  check
    "a variable that is not a parameter of the extern procedure is not \
     determined at its entry"
    None
    (K.keep_repl s_pos (t0 +/ L 0) "a");
  check
    "the argument by reference gets the parameter of the extern procedure at \
     the return (re-arg)"
    (Some (DAt (ret0, "y")))
    (K.keep_repl s_pos t1 "r");
  check
    "an argument by value keeps its value after the extern procedure \
     (re-return)"
    (Some (DAt (t0, "a")))
    (K.keep_repl s_pos t1 "a");
  check "in a frame of G, p is changed by p = 5"
    (Some (DUpd (DAt (t1 +/ L 0, "p"), Num 0, Num 5)))
    (K.keep_repl s_pos (t1 +/ L 1) "p");
  check "p at the entry of G is the argument r"
    (Some (DAt (t1, "r")))
    (K.keep_repl s_pos (t1 +/ L 0) "p");
  check "nothing in a frame of an extern procedure (no program rule)" None
    (K.keep_repl s_pos (t0 +/ L 1) "x");
  report
    (K.return_of (Seq.mk (List.filter (fun f -> f <> mkQ ret0) base) []) t0
    = None)
    "a return state needs Q" "";

  (* repeat: the state h.$ of the repeat; re-rep at the entry of the
     iteration, re-rep-ret after it *)
  let h = sv "h" in
  let h2 = h +/ L 2 and hd = h +/ Dollar in
  let hb =
    [ K.tar_eq h 3; mkQ hd; mkQ (hd +/ L 0); mkQ (hd +/ Hash); mkQ (h +/ Hash) ]
  in
  let s_h = Seq.mk hb [] in
  check "the iteration starts with the values of the repeat (re-rep)"
    (Some (DAt (hd, "i")))
    (K.keep_repl s_h (hd +/ L 0) "i");
  check "every variable at the repeat, also one H does not mention"
    (Some (DAt (hd, "k")))
    (K.keep_repl s_h (hd +/ L 0) "k");
  check
    "after the repeat, every variable has its value at the return of the \
     iteration (re-rep-ret)"
    (Some (DAt (hd +/ Hash, "i")))
    (K.keep_repl s_h (h +/ Hash) "i");
  check "h.$ after line 1 has its values (re-keep)"
    (Some (DAt (h +/ L 1, "k")))
    (K.keep_repl (Seq.add_ante [ mkQ (h +/ L 1) ] s_h) hd "k");
  accepts "tar-rep at h.$: the target is H" (fun () ->
      let a = K.step_forward (Seq.mk [ K.tar_eq h 3; mkQ hd ] []) hd in
      match a.prems with
      | [ (p, _, _) ] when FS.mem (K.tar_eq hd 3) p.ante && a.name = "tar-rep"
        ->
          ()
      | _ -> K.fail "no @h.$ tar = H by tar-rep");
  accepts "step: line 1 of H leads to h.$" (fun () ->
      match
        (K.step_forward (Seq.mk [ K.tar_eq h 3; mkQ (h +/ L 1) ] []) (h +/ L 1))
          .prems
      with
      | [ (p, _, _) ] when FS.mem (mkQ hd) p.ante -> ()
      | _ -> K.fail "not h.$");
  accepts "no-line: h.2, the line of the repeat, is no state" (fun () ->
      K.closing (Seq.mk [ K.tar_eq h 3; mkQ h2 ] []));
  accepts "no-rep: G has no repeat" (fun () ->
      K.closing (Seq.mk [ K.tar_eq h 2; mkQ hd ] []));
  rejects "no-rep: not at H" (fun () ->
      K.closing (Seq.mk [ K.tar_eq h 3; mkQ hd ] []));
  accepts "pred-call: Q(h.$.0) and Q(h.#) give Q(h.$.#)" (fun () ->
      K.pred_call
        (Seq.mk [ K.tar_eq h 3; mkQ hd; mkQ (hd +/ L 0); mkQ (h +/ Hash) ] [])
        h Dollar);
  accepts "pred-line: h.1 before h.$" (fun () ->
      match (K.pred_line (Seq.mk [ K.tar_eq h 3; mkQ hd ] []) hd).prems with
      | [ (p, _, _) ] when FS.mem (mkQ (h +/ L 1)) p.ante -> ()
      | _ -> K.fail "not h.1");
  accepts "in-any-L at H: the letters 0, 1, 2, $ and #" (fun () ->
      let f = Mem (x, h, RAny) in
      if
        List.length
          (K.mem_any_l (Seq.mk [ K.tar_eq h 3; mkQ h; mkQ x; f ] []) f).prems
        <> 5
      then K.fail "not 5 premises");
  (* in-any* (extension): below a state below h is below h *)
  let below = Mem (x, h, RStar (RLet (L 3))) and yx = Mem (h2, x, RStar RAny) in
  accepts "in-any*: x in h.3*, y in x.(any*) give y in h.(any*)" (fun () ->
      let a = K.mem_any_star (Seq.mk [ below; yx; mkQ h2 ] []) below yx in
      match a.prems with
      | [ (p, _, _) ] when FS.mem (Mem (h2, h, RStar RAny)) p.ante -> ()
      | _ -> K.fail "not added");
  rejects "in-any*: not from y in x.3* (the relation of y must be any*)"
    (fun () ->
      let y3 = Mem (h2, x, RStar (RLet (L 3))) in
      K.mem_any_star (Seq.mk [ below; y3; mkQ h2 ] []) below y3);
  rejects "in-any*: not without Q(y)" (fun () ->
      K.mem_any_star (Seq.mk [ below; yx ] []) below yx);
  (* inner: the numbers *)
  let lprog () =
    K.prog :=
      Parse.parse_program_string
        "fn E()\nfn F()\n  0 call E()\n  1 call E()\n  $ repeat\n"
  in
  accepts
    "in-inner-L: x in h.inner splits into the lines 0, 1 and 2 of F (n_F = 3)"
    (fun () ->
      lprog ();
      let f = Mem (x, h, RInner) in
      let a = K.mem_inner_l (Seq.mk [ K.tar_eq h 2; mkQ h; mkQ x; f ] []) f in
      match
        List.map
          (fun ((p : Seq.t), _, _) ->
            List.exists
              (fun i -> FS.mem (Mem (x, h, RLet (L i))) p.ante)
              [ 0; 1; 2 ])
          a.prems
      with
      | [ true; true; true ] -> ()
      | _ -> K.fail "not the lines 0, 1 and 2");
  rejects "in-inner-L: not without tar(h)" (fun () ->
      lprog ();
      let f = Mem (x, h, RInner) in
      K.mem_inner_l (Seq.mk [ mkQ h; mkQ x; f ] []) f);
  accepts "in-inner-R: x in h.5 gives x in h.inner, a logical rule" (fun () ->
      let f = Mem (x, h, RInner) in
      let a = K.mem_inner_r (Seq.mk [] [ f ]) f 5 in
      if a.kind <> K.Logical then K.fail "not logical");
  (* nom (Fig. 1 of Graetz 2027): @h x is x in h.eps *)
  accepts "nom: @h x in the succedent is x in h.eps" (fun () ->
      let f = Lab (h, Nom x) in
      let a = K.nom (Seq.mk [] [ f ]) f in
      match a.prems with
      | [ (p, _, _) ] when FS.mem (Mem (x, h, REps)) p.succ -> ()
      | _ -> K.fail "not rewritten");
  accepts "free: h.# and h.3 are distinct (# is a letter)" (fun () ->
      K.free (Seq.mk [ Mem (h +/ Hash, h +/ L 3, REps) ] []));
  accepts "free: h.$ and h.3 are distinct ($ is a letter)" (fun () ->
      K.free (Seq.mk [ Mem (h +/ Dollar, h +/ L 3, REps) ] []));
  accepts "free: h.$ and h.# are distinct" (fun () ->
      K.free (Seq.mk [ Mem (h +/ Dollar, h +/ Hash, REps) ] []));
  (* tau.# denotes a word for every tau: a cut may bring it in *)
  let pxr = Lab (x +/ Hash, Cmp (Le, Var ("i", Num 0), Num 0)) in
  accepts "cut: @x.# i <= 0" (fun () -> K.cut (Seq.mk [] [ a ]) pxr);
  (* the end: an implicit line of its own after the last statement, unless
     the body ends with repeat (Def. 2.2); it returns with the same values
     (step, re-end); a label is the number of the line, or $ for a repeat *)
  accepts "end: h.# after h.1, with the same values" (fun () ->
      K.prog := Parse.parse_program_string "fn F(i)\n  0 i = 1\n";
      let s = Seq.mk [ K.tar_eq h 1; mkQ (h +/ L 1) ] [] in
      (match (K.step_forward s (h +/ L 1)).prems with
      | [ (p, _, _) ] when FS.mem (mkQ (h +/ Hash)) p.ante -> ()
      | _ -> K.fail "not the return state");
      if K.keep_repl s (h +/ Hash) "i" <> Some (DAt (h +/ L 1, "i")) then
        K.fail "other values");
  (* the rules of Fig. 2 at F: 0 if, 1 call, 2 the end *)
  let fig4 () =
    K.prog :=
      Parse.parse_program_string
        "fn F(i)\n  0 if i <= 0 return\n  1 call F(i)\n"
  in
  let tf = K.tar_eq h 1 in
  rejects "pred-line: not without tar(h)" (fun () ->
      fig4 ();
      K.pred_line (Seq.mk [ mkQ (h +/ L 2) ] []) (h +/ L 2));
  accepts "pred-line: h.1 before the end" (fun () ->
      fig4 ();
      K.pred_line (Seq.mk [ tf; mkQ (h +/ L 2) ] []) (h +/ L 2));
  accepts "no-line: h.3 after the end" (fun () ->
      fig4 ();
      K.closing (Seq.mk [ tf; mkQ (h +/ L 3) ] []));
  rejects "no-line: not h.2, the end" (fun () ->
      fig4 ();
      K.closing (Seq.mk [ tf; mkQ (h +/ L 2) ] []));
  accepts "pred-call: Q(h.1.0) and Q(h.2) give Q(h.1.#)" (fun () ->
      fig4 ();
      K.pred_call
        (Seq.mk
           [ tf; mkQ (h +/ L 1); mkQ (h +/ L 1 +/ L 0); mkQ (h +/ L 2) ]
           [])
        h (L 1));
  rejects "pred-call: not without Q(h.1.0)" (fun () ->
      fig4 ();
      K.pred_call (Seq.mk [ tf; mkQ (h +/ L 1); mkQ (h +/ L 2) ] []) h (L 1));
  accepts "no-child: x in h.#.any" (fun () ->
      fig4 ();
      K.closing (Seq.mk [ mkQ x; Mem (x, h +/ Hash, RAny) ] []));
  rejects "no-child: not Q(h.#.0) alone" (fun () ->
      fig4 ();
      K.closing (Seq.mk [ mkQ (h +/ Hash +/ L 0) ] []));
  accepts "no-call: x in h.0.any at an if" (fun () ->
      fig4 ();
      K.closing
        (Seq.mk [ tf; mkQ (h +/ L 0); mkQ x; Mem (x, h +/ L 0, RAny) ] []));
  rejects "no-call: not at a call" (fun () ->
      fig4 ();
      K.closing
        (Seq.mk [ tf; mkQ (h +/ L 1); mkQ x; Mem (x, h +/ L 1, RAny) ] []));
  accepts "pred-return at the end: one premise" (fun () ->
      fig4 ();
      if
        List.length
          (K.pred_return
             (Seq.mk [ tf; mkQ (h +/ L 2); mkQ (h +/ Hash) ] [])
             h 2)
            .prems
        <> 1
      then K.fail "two premises");
  accepts "pred-return at the if: two premises" (fun () ->
      fig4 ();
      if
        List.length
          (K.pred_return
             (Seq.mk [ tf; mkQ (h +/ L 0); mkQ (h +/ Hash) ] [])
             h 0)
            .prems
        <> 2
      then K.fail "one premise");
  accepts "return after the call in line 1: Q(h.2)" (fun () ->
      fig4 ();
      match
        (K.return_
           (Seq.mk [ tf; mkQ (h +/ L 1); mkQ (h +/ L 1 +/ Hash) ] [])
           (h +/ L 1 +/ Hash))
          .prems
      with
      | [ (p, _, _) ] when FS.mem (mkQ (h +/ L 2)) p.ante -> ()
      | _ -> K.fail "not h.2");
  accepts "return: also at an if (no state h.0.# exists)" (fun () ->
      fig4 ();
      K.return_
        (Seq.mk [ tf; mkQ (h +/ L 0); mkQ (h +/ L 0 +/ Hash) ] [])
        (h +/ L 0 +/ Hash));
  accepts "re-ret at the if in line 0" (fun () ->
      fig4 ();
      if
        K.keep_repl
          (Seq.mk [ tf; mkQ (h +/ L 0); mkQ (h +/ Hash) ] [ mkQ (h +/ L 1) ])
          (h +/ Hash) "i"
        <> Some (DAt (h +/ L 0, "i"))
      then K.fail "no re-ret");
  accepts "no re-ret at the call in line 1" (fun () ->
      fig4 ();
      if
        K.keep_repl
          (Seq.mk [ tf; mkQ (h +/ L 1); mkQ (h +/ Hash) ] [ mkQ (h +/ L 2) ])
          (h +/ Hash) "i"
        <> None
      then K.fail "re-ret at a call");
  let body s =
    match (Parse.parse_program_string s).procs with
    | p :: _ -> Array.to_list p.body
    | [] -> []
  in
  let same what a b =
    report
      (match (body a, body b) with
      | x, y -> x = y
      | exception Parse.Parse_error _ -> false)
      what ""
  in
  let ends what s n =
    report
      (match body s with
      | l -> List.length l = n && List.nth l (n - 1) = Program.End
      | exception Parse.Parse_error _ -> false)
      what ""
  in
  ends "the end after an assignment" "fn F(x)\n  0 x = 1\n" 2;
  ends "the end after an if" "fn F(x)\n  0 if x <= 0 return\n" 2;
  ends "the end after a call" "fn F(x)\n  0 call F(x)\n" 2;
  ends "the end of an empty body" "fn F(x)\n" 1;
  same "the last line by its number: repeat" "fn F(x)\n  0 x = 1\n  1 repeat\n"
    "fn F(x)\n  0 x = 1\n  $ repeat\n";
  same "the labels are optional" "fn F(x)\n  x = 1\n  repeat\n"
    "fn F(x)\n  0 x = 1\n  $ repeat\n";
  let rejected what s =
    match Parse.parse_program_string s with
    | _ -> report false what "accepted"
    | exception Parse.Parse_error m -> report true what ("rejected (" ^ m ^ ")")
  in
  rejected "a wrong number as the label" "fn F(x)\n  0 x = 1\n  2 repeat\n";
  rejected "the label $ at an if" "fn F(x)\n  $ if x <= 0 return\n";
  rejected "the label $ at an assignment" "fn F(x)\n  $ x = 1\n";
  rejected "the label $ at a call" "fn F(x)\n  $ call F(x)\n";
  rejected "a body of repeat alone (ill-empty)" "fn F(x)\n  $ repeat\n";
  rejected "a body of repeat alone, without its label"
    "fn M(x)\n  0 call F(x)\n\nfn F(x)\n  repeat\n";
  rejected "pass is no statement" "fn F(x)\n  0 pass\n";

  let unknown () =
    K.prog := Parse.parse_program_string "extern U(x)\nfn F(x)\n  0 call U(x)\n"
  in
  accepts "members: x in h.$.$*, y in x.1 give y in h.$.$*.1" (fun () ->
      unknown ();
      let r = RSeq (RLet Dollar, RSeq (RStar (RLet Dollar), RLet (L 1))) in
      let s =
        Seq.mk
          [ Mem (x, h +/ Dollar, RStar (RLet Dollar)) ]
          [ Mem (x +/ L 1, h, r) ]
      in
      ignore (Derived.mem_ax s));

  (* the one-point rule: the guard at the end of a word, a conjunct of it,
     under further quantifiers *)
  let resp = Var ("response", Num 0) and auth = Var ("auth_id", Num 0) in
  let instance_in what (a : K.app) want =
    match a.prems with
    | [ (p, _, _) ] when FS.mem want p.ante -> ()
    | _ -> raise (K.Inapplicable what)
  in
  accepts "one-point: forall r. (<#>(response == r) -> P) at h.#" (fun () ->
      let f =
        norm_sf
        @@ Lab
             ( h,
               AllI
                 ( "r",
                   Imp
                     ( Dia (RLet Hash, Cmp (Eq, resp, LV "r")),
                       Cmp (Le, LV "r", Num 0) ) ) )
      in
      let a = Derived.one_point (Seq.mk [ mkQ h; f ] []) f in
      instance_in "instance" a
        (norm_sf
           (Lab
              ( h,
                Imp
                  ( Dia (RLet Hash, Cmp (Eq, resp, dist_t (h +/ Hash) resp)),
                    Cmp (Le, dist_t (h +/ Hash) resp, Num 0) ) ))));
  accepts
    "one-point: forall r. forall a. (<#>(response == r && auth_id == a) -> P)"
    (fun () ->
      let g = And (Cmp (Eq, resp, LV "r"), Cmp (Eq, auth, LV "a")) in
      let f =
        norm_sf
        @@ Lab
             ( h,
               AllI
                 ( "r",
                   AllI ("a", Imp (Dia (RLet Hash, g), Cmp (Le, LV "a", LV "r")))
                 ) )
      in
      ignore (Derived.one_point (Seq.mk [ mkQ h; f ] []) f));
  rejects "one-point: no guard t == k" (fun () ->
      let f =
        norm_sf
        @@ Lab
             ( h,
               AllI ("r", Imp (Cmp (Le, resp, LV "r"), Cmp (Le, LV "r", Num 0)))
             )
      in
      Derived.one_point (Seq.mk [ mkQ h; f ] []) f);

  (* / and % as in SMT-LIB: Euclidean, 0 <= a % b < |b| *)
  report
    (List.for_all
       (fun (a, b, q, r) -> Ast.ediv a b = q && Ast.emod a b = r)
       [
         (7, 2, 3, 1);
         (-7, 2, -4, 1);
         (7, -2, -3, 1);
         (-7, -2, 4, 1);
         (6, 3, 2, 0);
       ])
    "div and mod are Euclidean" "";

  (* use_proved: each file once (no cycle, no two ways to a file) *)
  let dir =
    Filename.concat
      (Filename.get_temp_dir_name ())
      (Printf.sprintf "qda-test-%d" (Unix.getpid ()))
  in
  (try Unix.mkdir dir 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  (* the formulas of an input file are its code blocks *)
  let write_text n s =
    let oc = open_out (Filename.concat dir n) in
    output_string oc s;
    close_out oc
  in
  let write n s =
    write_text n
      (if Parse.is_input_file n then "# A test\n\n```qda\n" ^ s ^ "```\n" else s)
  in
  write "p.repeat" "fn F()\n";
  write "a.qda.md" "program \"p.repeat\";\nuse_proved \"b.qda.md\";\n";
  write "b.qda.md" "program \"p.repeat\";\nuse_proved \"a.qda.md\";\n";
  write "c.qda.md"
    "program \"p.repeat\";\n\
     use_proved \"d.qda.md\";\n\
     use_proved \"e.qda.md\";\n";
  write "d.qda.md"
    "program \"p.repeat\";\nuse_proved \"e.qda.md\";\nassert u by t: TRUE;\n";
  write "e.qda.md" "program \"p.repeat\";\nassert t: &tar == F -> TRUE;\n";
  let parse_fails what n =
    match Parse.parse_input_file (Filename.concat dir n) with
    | _ -> report false what "accepted"
    | exception Parse.Parse_error m -> report true what ("rejected (" ^ m ^ ")")
  in
  parse_fails "use_proved: a cycle" "a.qda.md";
  parse_fails "use_proved: two ways to a file" "c.qda.md";
  report
    (match Parse.parse_input_file (Filename.concat dir "d.qda.md") with
    | i ->
        List.exists (fun (g : Parse.goal) -> g.gname = "t" && g.gassume) i.goals
    | exception _ -> false)
    "use_proved: a chain" "";
  (* linking (cyclist qda run, cyclist qda link): a body in one file only
     (where its fn is written: a file included or given twice counts once),
     the same parameters in every declaration *)
  write "l1.repeat" "fn A(x)\n  0 x = 1\n";
  write "l2.repeat" "fn A(x)\n  0 x = 2\n";
  write "lc.repeat" "extern A(x)\n\nfn M(y)\n  0 call A(ref y)\n";
  write "lw.repeat" "extern A(x, y)\n";
  write "ld.repeat" "fn D(x)\n  0 x = 0\n";
  write "lp.repeat" "include \"ld.repeat\"\n\nfn P(x)\n  0 call D(ref x)\n";
  write "lq.repeat" "include \"ld.repeat\"\n\nfn Q(x)\n  0 call D(ref x)\n";
  write "lr.repeat" "include \"lp.repeat\"\ninclude \"lq.repeat\"\n";
  write "l3.repeat" "fn A(x)\n  0 x = 1\n";
  let in_dir = List.map (Filename.concat dir) in
  let link_fails what fs =
    match Parse.parse_program_files (in_dir fs) with
    | _ -> report false what "accepted"
    | exception Parse.Parse_error m -> report true what ("rejected (" ^ m ^ ")")
  in
  report
    (match Parse.parse_program_files (in_dir [ "lc.repeat"; "l1.repeat" ]) with
    | p -> Program.find_proc_by_name p "A" <> None
    | exception Parse.Parse_error _ -> false)
    "link: an extern gets the body of another file" "";
  link_fails "link: a body in two files"
    [ "lc.repeat"; "l1.repeat"; "l2.repeat" ];
  link_fails "link: the same body text in two files"
    [ "lc.repeat"; "l1.repeat"; "l3.repeat" ];
  List.iter
    (fun (what, fs) ->
      report
        (match Parse.parse_program_files (in_dir fs) with
        | p ->
            List.length
              (List.filter (fun (q : Program.proc) -> q.name = "D") p.procs)
            = 1
        | exception Parse.Parse_error _ -> false)
        what "")
    [
      ( "link: a file included by two files counts once",
        [ "lp.repeat"; "lq.repeat" ] );
      ("link: a diamond of includes in one program", [ "lr.repeat" ]);
      ( "link: a file given and included counts once",
        [ "lp.repeat"; "ld.repeat" ] );
    ];
  link_fails "link: other parameters" [ "lc.repeat"; "lw.repeat"; "l1.repeat" ];
  report
    (match
       Parse.parse_program_files
         (in_dir [ "lc.repeat"; "l1.repeat"; "l1.repeat" ])
     with
    | p -> Program.find_proc_by_name p "A" <> None
    | exception Parse.Parse_error _ -> false)
    "link: a file given twice counts once" "";
  write "ly.repeat" "include \"lz.repeat\"\n";
  write "lz.repeat" "include \"ly.repeat\"\n";
  link_fails "program: a cycle of includes" [ "ly.repeat" ];
  (* the program of an input file: the files of all its program
     statements together, and with the programs of the files it reads *)
  write "pm.qda.md" "program \"lc.repeat\";\nprogram \"l1.repeat\";\n";
  report
    (match Parse.parse_input_file (Filename.concat dir "pm.qda.md") with
    | i -> List.exists (fun (q : Program.proc) -> q.name = "A") i.program.procs
    | exception Parse.Parse_error _ -> false)
    "program: two program statements are one program" "";
  write "pt.qda.md" "program \"l1.repeat\";\nprogram \"l2.repeat\";\n";
  parse_fails "program: two program statements with a body in two files"
    "pt.qda.md";
  write "pu.qda.md" "program \"l1.repeat\";\nuse_proved \"pt.qda.md\";\n";
  parse_fails "program: a file read whose program has a body in two files"
    "pu.qda.md";
  write "pr1.qda.md" "program \"l1.repeat\";\n";
  write "pr2.qda.md" "program \"l2.repeat\";\n";
  write "pv.qda.md" "program \"l2.repeat\";\nuse_proved \"pr1.qda.md\";\n";
  parse_fails "program: a file read with a body in another file" "pv.qda.md";
  write "pw.qda.md"
    "program \"lc.repeat\";\n\
     use_proved \"pr1.qda.md\";\n\
     use_proved \"pr2.qda.md\";\n";
  parse_fails "program: two files read with a body in two files" "pw.qda.md";
  write "px.qda.md" "program \"lw.repeat\";\nuse_proved \"pr1.qda.md\";\n";
  parse_fails "program: a file read with other parameters" "px.qda.md";
  write "py.qda.md" "program \"lc.repeat\";\nuse_proved \"pr1.qda.md\";\n";
  report
    (match Parse.parse_input_file (Filename.concat dir "py.qda.md") with
    | _ -> true
    | exception Parse.Parse_error _ -> false)
    "program: a file read with the body of an extern" "";
  (* the text around the code blocks is ignored, but counts for the lines *)
  let names n =
    List.map
      (fun (g : Parse.goal) -> g.gname)
      (Parse.parse_input_file (Filename.concat dir n)).goals
  in
  let program = "```qda\nprogram \"p.repeat\";\n```\n" in
  write_text "t.qda.md"
    ("# T\u{e9}xt\n\nassert no: `x`;\n\n" ^ program
   ^ "```text\n\
      assert no: TRUE;\n\
      ```\n\
      ```qda\n\
      assert a:\n\
      ```\n\
      more text\n\
      ```qda\n\
     \  TRUE;\n\
      ```\n"
   ^ "````markdown\n\
      ```qda\n\
      assert no: TRUE;\n\
      ```\n\
      ````\n\
      ```qda\n\
      assert b: TRUE;\n\
      ```\n");
  report
    (names "t.qda.md" = [ "a"; "b" ])
    "the formulas are the code blocks ```qda" "";
  let file = Filename.concat dir "t.qda.md" in
  let sum = Parse.file_sum file in
  let sum_of s =
    write_text "t.qda.md" s;
    Parse.file_sum file
  in
  let one = program ^ "```qda\nassert a: TRUE;\n```\n" in
  report
    (sum_of one = sum_of ("Another text.\n\n" ^ one))
    "the text does not change the checksum" "";
  report
    (sum_of one <> sum
    && sum_of one <> sum_of (program ^ "```qda\nassert a: FALSE;\n```\n"))
    "the formulas change it" "";
  let fails_with what msg s =
    write_text "t.qda.md" s;
    match Parse.parse_input_file file with
    | _ -> report false what "accepted"
    | exception Parse.Parse_error m ->
        report
          (m = file ^ ":" ^ msg
          || String.starts_with ~prefix:(file ^ ":" ^ msg) m)
          what
          ("rejected (" ^ m ^ ")")
  in
  fails_with "an error at its line of the file" "7:"
    ("Text.\n\n" ^ program ^ "```qda\nassert a TRUE;\n```\n");
  fails_with "a code block that does not end"
    "4:1: this code block does not end"
    (program ^ "```qda\nassert a: TRUE;\n");
  fails_with "a file without formulas" "1:1: no formulas" "assert a: TRUE;\n";
  let not_read = ": this code block is not read" in
  fails_with "an indented code block of qda" ("7:1" ^ not_read)
    (program ^ "\n1. An item:\n\n   ```qda\n   assert a: TRUE;\n   ```\n");
  fails_with "a code block ~~~qda" ("4:1" ^ not_read)
    (program ^ "~~~qda\nassert a: TRUE;\n~~~\n");
  fails_with "a code block of qda with more words" ("4:1" ^ not_read)
    (program ^ "```qda x\nassert a: TRUE;\n```\n");
  write_text "t.qda.md"
    (program
   ^ "Text `assert a: TRUE;` and ```qda assert b: TRUE;```.\n\n\
      ````markdown\n\
     \  ```qda\n\
      ~~~qda\n\
      ````\n");
  report
    (match Parse.parse_input_file file with
    | i -> i.goals = []
    | exception Parse.Parse_error _ -> false)
    "inline code and a code block of qda in another block are text" "";
  fails_with "a comment in the formulas" "5:17:"
    (program ^ "```qda\nassert a: TRUE; // why\n```\n");
  fails_with "a comment /* */ in the formulas" "5:11:"
    (program ^ "```qda\nassert a: /* why */ TRUE;\n```\n");
  fails_with "a by clause of an assumption"
    "5:10: an assumption has no by clause"
    (program ^ "```qda\nassume a by b: TRUE;\n```\n");
  fails_with "by a later name" " by b: no assumption or assertion before"
    (program ^ "```qda\nassert a by b: TRUE;\nassert b: TRUE;\n```\n");
  fails_with "by and nothing" "5:12: expected a name"
    (program ^ "```qda\nassert a by: TRUE;\n```\n");
  write_text "t.qda.md"
    (program ^ "```qda\nassert_helper a: TRUE;\nassert b by a: TRUE;\n```\n");
  report
    (List.map
       (fun (g : Parse.goal) -> (g.gname, g.ghelper))
       (Parse.parse_input_file file).goals
    |> List.sort compare
    = [ ("a", true); ("b", false) ])
    "assert_helper marks a helper" "";
  write_text "t.qda.md"
    (program
   ^ "```qda\n\
      assume a: TRUE;\n\
      assert b: TRUE;\n\
      assert c by a, b: TRUE;\n\
      assert d: TRUE;\n\
      ```\n");
  let bys =
    List.map
      (fun (g : Parse.goal) -> (g.gname, g.gusing))
      (Parse.parse_input_file file).goals
  in
  report
    (List.sort compare bys
    = [ ("a", []); ("b", []); ("c", [ "a"; "b" ]); ("d", []) ])
    "a by clause names assumptions and assertions" "";
  write_text "t.qda" "assert a: TRUE;\n";
  parse_fails "a .qda file" "t.qda";
  List.iter
    (fun n -> Sys.remove (Filename.concat dir n))
    [ "t.qda"; "t.qda.md" ];
  (* c ? t : t' between -> and ||: equal formulas parse equally, and the
     printed formula parses to itself *)
  write "q.repeat" "fn F(x, y)\n";
  write "q.qda.md"
    ("program \"q.repeat\";\n"
   ^ "assert a1: x == 1 -> y == 1 ? 1 : 0;\n\
      assert a2: x == 1 -> (y == 1 ? 1 : 0);\n"
   ^ "assert a3: (x == 1 -> y == 1) ? 1 : 0;\n"
   ^ "assert b1: x == 1 || y == 1 ? x : y;\n\
      assert b2: (x == 1 || y == 1) ? x : y;\n"
   ^ "assert c1: x == 1 ? 1 : y == 1 ? 2 : 0;\n\
      assert c2: x == 1 ? 1 : (y == 1 ? 2 : 0);\n");
  let forms n =
    List.map
      (fun (g : Parse.goal) -> (g.gname, g.gform))
      (Parse.parse_input_file (Filename.concat dir n)).goals
  in
  let fs = forms "q.qda.md" in
  let f n = List.assoc n fs in
  report
    (f "a1" = f "a2" && f "a1" <> f "a3")
    "?: binds stronger than ->"
    (Ast.string_of_form (f "a1"));
  report
    (f "b1" = f "b2")
    "?: binds weaker than ||"
    (Ast.string_of_form (f "b1"));
  report
    (f "c1" = f "c2")
    "?: is right-associative"
    (Ast.string_of_form (f "c1"));
  write "r.qda.md"
    ("program \"q.repeat\";\n"
    ^ String.concat ""
        (List.map
           (fun (n, g) -> "assert " ^ n ^ ": " ^ Ast.string_of_form g ^ ";\n")
           fs));
  report (forms "r.qda.md" = fs) "?: printed and parsed again" "";
  (* a relation as the argument of an abbreviation *)
  write "s.qda.md"
    ("program \"q.repeat\";\n"
   ^ "define \\Both(alpha, phi) := <alpha>phi && [alpha.any*]phi;\n"
   ^ "define \\Ret(beta, y) := \\Both(beta.#, y == 1);\n"
   ^ "define \\Mix(alpha, z) := <alpha>(z == alpha);\n"
   ^ "assert a1: \\Both(0, x == 1);\n\
      assert a2: <0>(x == 1) && [0.any*](x == 1);\n"
   ^ "assert b1: \\Both((1 | $)*.inner, x == 1);\n\
      assert b2: <(1 | $)*.inner>(x == 1) && [((1 | $)*.inner).any*](x == 1);\n"
   ^ "assert c1: \\Ret(eps, y);\n\
      assert c2: <eps.#>(y == 1) && [(eps.#).any*](y == 1);\n"
   ^ "assert d1: \\Mix(3, x);\nassert d2: <3>(x == 3);\n");
  let fs = forms "s.qda.md" in
  List.iter
    (fun n ->
      report
        (List.assoc (n ^ "1") fs = List.assoc (n ^ "2") fs)
        "a relation as an argument"
        (Ast.string_of_form (List.assoc (n ^ "1") fs)))
    [ "a"; "b"; "c"; "d" ];
  List.iter
    (fun (what, item) ->
      write "s.qda.md"
        ("program \"q.repeat\";\ndefine \\Dia(alpha, phi) := <alpha>phi;\n"
       ^ item);
      parse_fails what "s.qda.md")
    [
      ("a formula for a relation", "assert a: \\Dia(x == 1, y == 1);\n");
      ("a relation for a formula", "assert a: \\Dia(0, any*);\n");
      ("a variable for a relation", "assert a: \\Dia(x, y == 1);\n");
      ("a relation that is not a parameter", "define \\D(phi) := <alpha>phi;\n");
      ("a parameter outside its abbreviation", "assert a: <alpha>(x == 1);\n");
    ];
  (* &state == s, the nominal; a state is no value *)
  write "s.qda.md"
    ("program \"q.repeat\";\n"
   ^ "assert a: forall[any*] s. [any*](&state == s);\n\
      assert b: forall[any*] s. [any*](&state != s);\n"
   ^ "assert c: forall[any*] s. here t. @s &state == t || !@s &state != t;\n"
   ^ "define \\Here(s) := &state == s;\n\
      assert d: forall[any*] x. <0>\\Here(x);\n");
  let fs = forms "s.qda.md" in
  let nom s = Ast.Nom (Ast.sv s) in
  report
    (List.assoc "a" fs = AllB (RStar RAny, "s", Box (RStar RAny, nom "s")))
    "&state == s is the nominal"
    (Ast.string_of_form (List.assoc "a" fs));
  report
    (List.assoc "b" fs = AllB (RStar RAny, "s", Box (RStar RAny, Not (nom "s"))))
    "&state != s is its negation"
    (Ast.string_of_form (List.assoc "b" fs));
  report
    (List.assoc "d" fs = AllB (RStar RAny, "x", Dia (RLet (L 0), nom "x")))
    "a state as an argument"
    (Ast.string_of_form (List.assoc "d" fs));
  write "r.qda.md"
    ("program \"q.repeat\";\n"
    ^ String.concat ""
        (List.map
           (fun (n, g) -> "assert " ^ n ^ ": " ^ Ast.string_of_form g ^ ";\n")
           fs));
  report (forms "r.qda.md" = fs) "&state: printed and parsed again" "";
  List.iter
    (fun (what, item) ->
      write "s.qda.md" ("program \"q.repeat\";\n" ^ item);
      parse_fails what "s.qda.md")
    [
      ("@s, s not bound", "assert a: @s (x == 1);\n");
      ("@s, s a program variable", "assert a: @x (y == 1);\n");
      ("@s outside its binder", "assert a: (here s. x == 1) && @s (x == 1);\n");
      ( "@s in an abbreviation, s not a parameter",
        "define \\D := @s (x == 1);\nassert a: \\D;\n" );
      ("@s, s a number", "assert a: here s. forall s. @s (x == 1);\n");
      ("&state == s, s not bound", "assert a: &state == s;\n");
      ("&state == 3", "assert a: &state == 3;\n");
      ("&state == s + 1", "assert a: here s. &state == s + 1;\n");
      ("&state + 1", "assert a: here s. &state + 1 == s;\n");
      ("&state <= s", "assert a: here s. &state <= s;\n");
      ("&state == @s &state", "assert a: here s. &state == @s &state;\n");
      ("x == &state", "assert a: here s. x == &state;\n");
      ("a state as a formula", "assert a: here s. <0>s;\n");
      ("a state as a formula after @", "assert a: here s. here t. @s t;\n");
      ("a state as a value", "assert a: here s. s == x;\n");
      ("a state as an array", "assert a: here s. s[0] == x;\n");
    ];
  (* a keyword is no name *)
  let keyword what parse =
    match parse () with
    | _ -> report false what "accepted"
    | exception Parse.Parse_error m ->
        report
          (Str.string_match (Str.regexp ".*is a keyword, not a name$") m 0)
          what
          ("rejected (" ^ m ^ ")")
  in
  let qda item () =
    write "s.qda.md" ("program \"q.repeat\";\n" ^ item);
    ignore (forms "s.qda.md")
  in
  let program s () = ignore (Parse.parse_program_string s) in
  List.iter
    (fun k ->
      keyword (k ^ " as a variable") (program ("fn F(x)\n  0 " ^ k ^ " = 5\n"));
      keyword (k ^ " as a parameter") (program ("fn F(" ^ k ^ ")\n"));
      keyword (k ^ " as a procedure") (program ("fn " ^ k ^ "()\n"));
      keyword (k ^ " as a state")
        (qda ("assert a: forall[any*] " ^ k ^ ". x == 1;\n"));
      keyword (k ^ " as a number")
        (qda ("assert a: forall " ^ k ^ ". x == 1;\n")))
    Parse.keywords;
  List.iter
    (fun k ->
      if k <> "TRUE" && k <> "FALSE" then
        keyword (k ^ " as a value") (qda ("assert a: x == " ^ k ^ ";\n")))
    Parse.keywords;
  qda
    "define \\D(alpha, phi) := <alpha>phi;\n\
     assert a: \\D(any, x == 1) && \\D(inner, x == abs(y)) && \\D((eps), x == \
     1) && \\D(empty, TRUE);\n"
    ();
  report true "keywords in their own meaning" "";
  (* cyclist qda link: verified when every assumption is discharged, from
     assertions that do not rest on it, of files proved about the code
     linked (the proofs of the files are recorded here, not made) *)
  write "ka.repeat" "extern F(x)\n";
  write "ka.qda.md"
    "program \"ka.repeat\";\nassume fPost:\n  &tar == F -> <#>(x == 1);\n";
  write "kl.repeat" "fn F(x)\n  0 x = 1\n";
  write "kl.qda.md"
    "program \"kl.repeat\";\nuse_proved \"ka.qda.md\";\nassert fPost;\n";
  (* an assumption of a file read is proved here only by assert NAME; (with
     its formula), not because its procedure has a body here *)
  let goal_of file n =
    List.find_opt
      (fun (g : Parse.goal) -> g.gname = n)
      (Parse.parse_input_file (Filename.concat dir file)).goals
  in
  report
    (match goal_of "kl.qda.md" "fPost" with
    | Some g -> (not g.gassume) && g.gfile = None
    | None -> false)
    "assert NAME; proves the assumption NAME of a file read" "";
  write "km.qda.md"
    "program \"kl.repeat\";\nuse_proved \"ka.qda.md\";\nassert t:\n  TRUE;\n";
  report
    (goal_of "km.qda.md" "fPost" = None)
    "an assumption of a file read about a procedure with a body here is no \
     obligation"
    "";
  write "km.qda.md" "program \"kl.repeat\";\nassert fPost;\n";
  report
    (match Parse.parse_input_file (Filename.concat dir "km.qda.md") with
    | _ -> false
    | exception Parse.Parse_error _ -> true)
    "assert NAME; without an assumption NAME of a file read is rejected" "";
  Sys.remove (Filename.concat dir "km.qda.md");
  write "kc.repeat" "extern F(x)\n\nfn M(y)\n  0 call F(ref y)\n";
  write "kc.qda.md"
    "program \"kc.repeat\";\n\
     use_proved \"ka.qda.md\";\n\
     assert mPost by fPost:\n\
    \  &tar == M -> <#>(y == 1);\n";
  write "kp.repeat" "fn A(x)\n  0 x = 1\n";
  write "kp.qda.md"
    "program \"kp.repeat\";\n\
     assume p:\n\
    \  &tar == A -> <#>(x == 2);\n\
     assert q by p:\n\
    \  &tar == A -> <#>(x == 2);\n";
  write "k1.repeat" "fn A(x)\n  0 x = 1\n";
  write "k1.qda.md"
    "program \"k1.repeat\";\nassert a1:\n  &tar == A -> <#>(x == 1);\n";
  write "k2.repeat" "fn A(x)\n  0 x = 2\n";
  write "k2.qda.md"
    "program \"k2.repeat\";\nassert a2:\n  &tar == A -> <#>(x == 2);\n";
  write "k3.repeat" "extern A(x)\n\nfn M(y)\n  0 call A(ref y)\n";
  write "k3.qda.md"
    "program \"k3.repeat\";\n\
     use_proved \"k1.qda.md\";\n\
     use_proved \"k2.qda.md\";\n\
     assert bad by a1, a2:\n\
    \  &tar == A -> <#>(x == 3);\n";
  write "kd.qda.md"
    "program \"kc.repeat\";\n\
     use_proved \"kl.qda.md\";\n\
     assert mPost by fPost:\n\
    \  &tar == M -> <#>(y == 1);\n";
  write "kn.repeat" "extern F(x)\n\nfn N(y)\n  0 call F(ref y)\n";
  write "kn.qda.md" "program \"kn.repeat\";\nassert t:\n  TRUE;\n";
  let proved =
    [
      "kn.qda.md";
      "ka.qda.md";
      "kl.qda.md";
      "kc.qda.md";
      "kd.qda.md";
      "kp.qda.md";
      "k1.qda.md";
      "k2.qda.md";
      "k3.qda.md";
    ]
  in
  List.iter
    (fun n ->
      write_text (n ^ ".verified")
        (Parse.record_text (Parse.file_sum (Filename.concat dir n))))
    proved;
  (* a record counts only with the trust version of the prover: one without
     a version (version 0) or of another version is outdated *)
  let kn = Filename.concat dir "kn.qda.md" in
  report
    (Parse.not_verified kn = None)
    "a record of this trust version counts" "";
  write_text "kn.qda.md.verified" (Parse.file_sum kn ^ "\n");
  report
    (Parse.not_verified kn
    = Some
        ( "outdated proof",
          Printf.sprintf "trust version 0, now %d" Parse.trust_version ))
    "a record without a trust version is outdated" "";
  write_text "kn.qda.md.verified"
    (Printf.sprintf "cyclist QDA\ntrust version %d\nchecksum %s\n"
       (Parse.trust_version - 1) (Parse.file_sum kn));
  report
    (Parse.not_verified kn <> None)
    "a record of the trust version before is outdated" "";
  write_text "kn.qda.md.verified"
    (Printf.sprintf "cyclist QDA\ntrust version %d\nchecksum %s\n"
       (Parse.trust_version + 1) (Parse.file_sum kn));
  report
    (Parse.not_verified kn
    = Some
        ( "obsolete prover",
          Printf.sprintf "trust version %d, file claims %d" Parse.trust_version
            (Parse.trust_version + 1) ))
    "a record of a newer trust version does not count: the prover is obsolete"
    "";
  write_text "kn.qda.md.verified" (Parse.record_text (Parse.file_sum kn));
  (* the report of the linker is not shown here *)
  let quiet f =
    flush stdout;
    let saved = Unix.dup Unix.stdout
    and null = Unix.openfile "/dev/null" [ Unix.O_WRONLY ] 0 in
    Unix.dup2 null Unix.stdout;
    Fun.protect
      ~finally:(fun () ->
        flush stdout;
        Unix.dup2 saved Unix.stdout;
        Unix.close saved;
        Unix.close null)
      f
  in
  let linked fs = quiet (fun () -> Link.link (in_dir fs)) in
  let verified what fs expected =
    match linked fs with
    | Ok (_, c) ->
        report (c = expected) what (if c then "verified" else "not verified")
    | Error m -> report false what ("error (" ^ m ^ ")")
  in
  verified "link: an assumption discharged by the library"
    [ "kc.qda.md"; "kl.qda.md" ]
    true;
  verified "link: an assumption without the library" [ "kc.qda.md" ] false;
  verified "link: the code of a file read linked with it" [ "kd.qda.md" ] true;
  verified "link: an extern without implementation, no assumption"
    [ "kn.qda.md" ] false;
  verified "link: an assumption discharged by an assertion that rests on it"
    [ "kp.qda.md" ] false;
  (match linked [ "k3.qda.md"; "k1.qda.md" ] with
  | Error m ->
      report true "link: a file read about other code" ("rejected (" ^ m ^ ")")
  | Ok _ -> report false "link: a file read about other code" "accepted");
  verified "link: a code file given" [ "kc.qda.md"; "kl.repeat" ] false;
  (* two bodies of A: neither the two files nor a client that reads both
     are linked *)
  write "ku1.repeat" "fn A(x)\n  0 x = 1\n";
  write "ku2.repeat" "fn A(x)\n  0 x = 2\n";
  write "kuc.repeat" "extern A(x)\n\nfn M(y)\n  0 call A(ref y)\n";
  write "ku1.qda.md"
    "program \"ku1.repeat\";\nassert setOne:\n  &tar == A -> <#>(x == 1);\n";
  write "ku2.qda.md"
    "program \"ku2.repeat\";\nassert setTwo:\n  &tar == A -> <#>(x == 2);\n";
  write "kuc.qda.md"
    "program \"kuc.repeat\";\n\
     use_proved \"ku1.qda.md\";\n\
     use_proved \"ku2.qda.md\";\n\
     assert setThree by setOne, setTwo:\n\
    \  &tar == A -> <#>(x == 3);\n";
  let two_bodies = [ "ku1.qda.md"; "ku2.qda.md"; "kuc.qda.md" ] in
  List.iter
    (fun n ->
      write_text (n ^ ".verified")
        (Parse.record_text (Parse.file_sum (Filename.concat dir n))))
    two_bodies;
  (match linked [ "ku1.qda.md"; "ku2.qda.md" ] with
  | Error m ->
      report true "link: two files with two bodies of a procedure"
        ("rejected (" ^ m ^ ")")
  | Ok _ ->
      report false "link: two files with two bodies of a procedure" "accepted");
  (match linked [ "kuc.qda.md" ] with
  | Error m ->
      report true "link: files read about two bodies of a procedure"
        ("rejected (" ^ m ^ ")")
  | Ok _ ->
      report false "link: files read about two bodies of a procedure" "accepted");
  List.iter
    (fun n -> Sys.remove (Filename.concat dir n))
    ([ "ku1.repeat"; "ku2.repeat"; "kuc.repeat" ]
    @ two_bodies
    @ List.map (fun n -> n ^ ".verified") two_bodies);
  (* a closed assumption: discharged by a file that defines its
     predicate and proves it *)
  write "kr.repeat" "extern F(x)\n";
  write "kr.qda.md"
    "program \"kr.repeat\";\n\
     predicate \\R(v);\n\
     assume r1: \\R(1);\n\
     assume fPost:\n\
    \  &tar == F -> <#>\\R(x);\n";
  write "ks.qda.md"
    "program \"kl.repeat\";\nuse_proved \"kr.qda.md\";\nassert fPost by r1;\n";
  write "kt.qda.md"
    "program \"kc.repeat\";\n\
     use_proved \"kr.qda.md\";\n\
     define \\R(v) := v == 1;\n\
     assert r1;\n\
     assert mPost by fPost:\n\
    \  &tar == M -> <#>(y == 1);\n";
  let with_axiom = [ "kr.qda.md"; "ks.qda.md"; "kt.qda.md" ] in
  List.iter
    (fun n ->
      write_text (n ^ ".verified")
        (Parse.record_text (Parse.file_sum (Filename.concat dir n))))
    with_axiom;
  verified
    "link: a closed assumption discharged by a file that defines its predicate"
    [ "kt.qda.md"; "ks.qda.md" ]
    true;
  verified "link: a closed assumption left" [ "ks.qda.md" ] false;
  (* another definition of R, under which r1 is false, used with the r1
     that kt proves for its definition *)
  write "kw.qda.md"
    "program \"kc.repeat\";\n\
     use_proved \"kr.qda.md\";\n\
     define \\R(v) := v == 2;\n\
     assert wrong by r1:\n\
    \  1 == 2;\n";
  write_text "kw.qda.md.verified"
    (Parse.file_sum (Filename.concat dir "kw.qda.md") ^ "\n");
  (match linked [ "kt.qda.md"; "kw.qda.md"; "ks.qda.md" ] with
  | Error m ->
      report true "link: a predicate defined in two files"
        ("rejected (" ^ m ^ ")")
  | Ok _ -> report false "link: a predicate defined in two files" "accepted");
  List.iter
    (fun n -> Sys.remove (Filename.concat dir n))
    [ "kw.qda.md"; "kw.qda.md.verified" ];
  List.iter
    (fun n -> Sys.remove (Filename.concat dir n))
    (("kr.repeat" :: with_axiom)
    @ List.map (fun n -> n ^ ".verified") with_axiom);
  Sys.remove (Filename.concat dir "kl.qda.md.verified");
  verified "link: a file not proved" [ "kc.qda.md"; "kl.qda.md" ] false;
  (* assumptions in two files that form a cycle (F ends if G does, and the
     other way round): discharged by a proof from the facts about the calls,
     with n smaller on the cycle F, G, F; not if G may call F with any n
     (kh: G calls F with n + 1, and the recursion does not end) *)
  let ends p = "&tar == " ^ p ^ " && <0>(0 <= n) -> <#>TRUE" in
  let step p =
    "&tar == " ^ p ^ " && <0>(0 <= n) && [any](<0>TRUE -> <#>TRUE) -> <#>TRUE"
  in
  write "kf.repeat"
    "extern G(n)\n\n\
     fn F(n)\n\
    \  0 if n <= 0 return\n\
    \  1 m = n - 1\n\
    \  2 call G(m)\n";
  write "kf.qda.md"
    ("program \"kf.repeat\";\nassume gEnds:\n  " ^ ends "G"
   ^ ";\nassert fStep:\n  " ^ step "F"
   ^ ";\n\
      assert fCalls:\n\
     \  &tar == F -> exists<0> e. [any](<any>TRUE -> &tar == G && <0>(0 <= n \
      && n < @e n));\n\
      assert fEnds by gEnds:\n\
     \  " ^ ends "F" ^ ";\n");
  write "kg.repeat" "extern F(n)\n\nfn G(n)\n  0 call F(n)\n";
  write "kg.qda.md"
    ("program \"kg.repeat\";\nassume fEnds:\n  " ^ ends "F"
   ^ ";\nassert gStep:\n  " ^ step "G" ^ ";\nassert gCalls:\n  "
   ^ "&tar == G && <0>(0 <= n) -> exists<0> e. [any](<any>TRUE -> &tar == F && \
      <0>(0 <= n && n <= @e n))" ^ ";\nassert gEnds by fEnds:\n  " ^ ends "G"
   ^ ";\n");
  write "kh.repeat" "extern F(n)\n\nfn G(n)\n  0 m = n + 1\n  1 call F(m)\n";
  write "kh.qda.md"
    ("program \"kh.repeat\";\nassume fEnds:\n  " ^ ends "F"
   ^ ";\nassert gStep:\n  " ^ step "G"
   ^ ";\n\
      assert gCalls:\n\
     \  &tar == G && <0>(0 <= n) -> [any](<any>TRUE -> &tar == F && <0>(0 <= \
      n));\n\
      assert gEnds by fEnds:\n\
     \  " ^ ends "G" ^ ";\n");
  let cycle = [ "kf.qda.md"; "kg.qda.md"; "kh.qda.md" ] in
  List.iter
    (fun n ->
      write_text (n ^ ".verified")
        (Parse.record_text (Parse.file_sum (Filename.concat dir n))))
    cycle;
  verified "link: assumptions that form a cycle, discharged with progress"
    [ "kf.qda.md"; "kg.qda.md" ]
    true;
  verified "link: assumptions that form a cycle without progress"
    [ "kf.qda.md"; "kh.qda.md" ]
    false;
  List.iter
    (fun n -> Sys.remove (Filename.concat dir n))
    ([ "kf.repeat"; "kg.repeat"; "kh.repeat" ]
    @ cycle
    @ List.map (fun n -> n ^ ".verified") cycle);
  List.iter
    (fun n -> Sys.remove (Filename.concat dir n))
    ([
       "kn.repeat";
       "ka.repeat";
       "kl.repeat";
       "kc.repeat";
       "kp.repeat";
       "k1.repeat";
       "k2.repeat";
       "k3.repeat";
     ]
    @ proved
    @ List.filter_map
        (fun n -> if n = "kl.qda.md" then None else Some (n ^ ".verified"))
        proved);
  (* an abbreviation \N never captures a plain name, so a formula read by
     use_proved means what it meant in its own proof: a definition below
     its use (1), an abbreviation of a file in between (2), an assumption
     proved by assert NAME; (3) *)
  write "v.repeat" "fn M(y)\n  0 y = y + 1\n";
  let keep_k = "&tar == M -> exists<0> e. <#>(K == @e K)"
  and grows_k = "&tar == M -> exists<0> e. <#>(K == @e K + 1)" in
  let same_form file n m =
    match (goal_of file n, goal_of file m) with
    | Some g, Some h -> g.gform = h.gform
    | _ -> false
  in
  write "vc.qda.md"
    ("program \"v.repeat\";\nassert keep:\n  " ^ keep_k
   ^ ";\ndefine \\K(v) := v;\n");
  write "va.qda.md"
    ("program \"v.repeat\";\n\
      use_proved \"vc.qda.md\";\n\
      assert same by keep:\n\
     \  &tar == M -> exists<0> e. <#>(y == @e y);\n\
      assert keepK:\n\
     \  " ^ keep_k ^ ";\n");
  report
    (same_form "va.qda.md" "keep" "keepK")
    "a definition below a use does not change a formula read" "";
  write "vd.qda.md" ("program \"v.repeat\";\nassert keep:\n  " ^ keep_k ^ ";\n");
  write "vb.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"vd.qda.md\";\n\
     define \\K(v) := v;\n\
     assert grows:\n\
    \  &tar == M -> exists<0> e. <#>(\\K(y) == @e \\K(y) + 1);\n";
  write "ve.qda.md"
    ("program \"v.repeat\";\n\
      use_proved \"vb.qda.md\";\n\
      assert same by keep:\n\
     \  &tar == M -> exists<0> e. <#>(y == @e y);\n\
      assert keepK:\n\
     \  " ^ keep_k ^ ";\n");
  report
    (same_form "ve.qda.md" "keep" "keepK")
    "an abbreviation of a file in between does not change a formula read" "";
  write "vu.qda.md"
    ("program \"v.repeat\";\nassume u:\n  " ^ grows_k ^ ";\nassert c by u:\n  "
   ^ grows_k ^ ";\ndefine \\K(v) := v;\n");
  write "vv.qda.md"
    ("program \"v.repeat\";\n\
      use_proved \"vu.qda.md\";\n\
      assert u;\n\
      assert uK:\n\
     \  " ^ grows_k ^ ";\n");
  report
    (same_form "vv.qda.md" "u" "uK")
    "assert NAME; proves the formula of the file read" "";
  List.iter
    (fun (what, text) ->
      write "vf.qda.md" ("program \"v.repeat\";\n" ^ text);
      parse_fails what "vf.qda.md")
    [
      ( "an abbreviation used above its definition",
        "assert a:\n  \\K == 1;\ndefine \\K := 2;\n" );
      ("an abbreviation without a backslash", "define K := 2;\n");
      ("relation R/2 (now a predicate)", "relation R/2;\n");
      ( "an abbreviation with an index",
        "define \\K := 2;\nassert a:\n  \\K[0] == 2;\n" );
      ("an assertion named like an abbreviation", "assert \\a:\n  TRUE;\n");
      ( "a definition that uses a name that is not a parameter",
        "define \\Pos := y > 0;\n" );
      ( "a definition that uses a state that is not a parameter",
        "define \\Same := y == @e y;\n" );
      ( "a bound name that starts with _ (reserved for renamed bound names)",
        "assert a:\n  forall _k_1. _k_1 == _k_1;\n" );
      ("an abbreviation whose name starts with _", "define \\_D := 1;\n");
      ("a program variable that starts with _", "assert a:\n  _y == 1;\n");
    ];
  write "vf.qda.md"
    "program \"v.repeat\";\n\
     define \\D__1(k__1) := k__1 > 0;\n\
     assert a:\n\
    \  forall k__1. \\D__1(k__1);\n";
  report
    (match goal_of "vf.qda.md" "a" with Some _ -> true | None -> false)
    "names with __ are names" "";
  (* a binder around a use binds only what the arguments name *)
  write "vf.qda.md"
    "program \"v.repeat\";\n\
     define \\Pos(v) := v > 0;\n\
     assert a:\n\
    \  forall y. (y == 5 -> \\Pos(y));\n\
     assert b:\n\
    \  forall y. (y == 5 -> y > 0);\n";
  report
    (same_form "vf.qda.md" "a" "b")
    "a binder around a use binds what the arguments name" "";
  (* an assertion read gets the hypothesis of an assumption that this file
     proves if its proof rests on the assumption, whatever file it comes
     from (here a file in between), and only then *)
  write "w0.qda.md" "program \"v.repeat\";\npredicate \\P;\nassume r:\n  \\P;\n";
  write "w1.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"w0.qda.md\";\n\
     assert c by r:\n\
    \  \\P;\n\
     assert d:\n\
    \  TRUE;\n";
  write "w2.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"w1.qda.md\";\n\
     define \\P := 1 == 2;\n\
     assert r by c, d;\n";
  report
    (match goal_of "w2.qda.md" "c" with
    | Some { gform = Imp _; _ } -> true
    | _ -> false)
    "use_proved: an assertion of a file in between that rests on an obligation \
     has its hypothesis"
    "";
  report
    (match goal_of "w2.qda.md" "d" with
    | Some { gform = Tru; _ } -> true
    | _ -> false)
    "use_proved: an assertion that does not rest on it has none" "";
  (* the definition of a predicate of a file read: a predicate over its
     arguments *)
  write "w3.qda.md"
    "program \"v.repeat\";\n\
     predicate \\Q(x);\n\
     assert q:\n\
    \  forall v. (\\Q(v) -> \\Q(v));\n";
  write "w4.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"w3.qda.md\";\n\
     define \\Q(x) := <#>(x == 0);\n\
     assert a by q:\n\
    \  TRUE;\n";
  parse_fails "a predicate defined by a formula about states" "w4.qda.md";
  write "w4.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"w3.qda.md\";\n\
     define \\Q(x) := x <= 0;\n\
     assert a by q:\n\
    \  TRUE;\n";
  report
    (match goal_of "w4.qda.md" "q" with Some _ -> true | None -> false)
    "a predicate defined by a formula about its arguments" "";
  (* a definition of a predicate that uses another abbreviation, defined
     above or below the use_proved *)
  let q_is file =
    match goal_of file "q" with
    | Some g ->
        g.gform
        = AllI ("v", Imp (Cmp (Eq, LV "v", Num 0), Cmp (Eq, LV "v", Num 0)))
    | None -> false
  in
  write "w4.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"w3.qda.md\";\n\
     define \\Z(x) := x == 0;\n\
     define \\Q(x) := \\Z(x);\n\
     assert a by q:\n\
    \  TRUE;\n";
  report (q_is "w4.qda.md")
    "a predicate defined by another abbreviation, defined below the use_proved"
    "";
  write "w4.qda.md"
    "program \"v.repeat\";\n\
     define \\Z(x) := x == 0;\n\
     use_proved \"w3.qda.md\";\n\
     define \\Q(x) := \\Z(x);\n\
     assert a by q:\n\
    \  TRUE;\n";
  report (q_is "w4.qda.md")
    "a predicate defined by another abbreviation, defined above the use_proved"
    "";
  write "w4.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"w3.qda.md\";\n\
     define \\Z(x) := &tar == M && x == 0;\n\
     define \\Q(x) := \\Z(x);\n\
     assert a by q:\n\
    \  TRUE;\n";
  parse_fails "a predicate defined by an abbreviation about states" "w4.qda.md";
  (* the names of assertions and assumptions are unique among a file and
     the files it reads, also those that no by names *)
  write "wd1.qda.md" "program \"v.repeat\";\nassert foo:\n  TRUE;\n";
  write "wd2.qda.md"
    "program \"v.repeat\";\n\
     predicate \\P;\n\
     assume r:\n\
    \  \\P;\n\
     assert foo by r:\n\
    \  \\P;\n";
  write "wd3.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"wd1.qda.md\";\n\
     use_proved \"wd2.qda.md\";\n\
     assert z:\n\
    \  TRUE;\n";
  parse_fails "two files read with the same name of an assertion" "wd3.qda.md";
  write "wd4.qda.md"
    "program \"v.repeat\";\nuse_proved \"wd3.qda.md\";\nassert z:\n  TRUE;\n";
  parse_fails
    "a file read that reads two files with the same name of an assertion"
    "wd4.qda.md";
  write "wd3.qda.md"
    "program \"v.repeat\";\nuse_proved \"wd1.qda.md\";\nassert foo:\n  TRUE;\n";
  parse_fails "a name of this file and of a file read" "wd3.qda.md";
  write "wd3.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"wd2.qda.md\";\n\
     define \\P := 1 == 1;\n\
     assert r;\n";
  report
    (match goal_of "wd3.qda.md" "r" with Some _ -> true | None -> false)
    "assert NAME; of an assumption read is no second declaration" "";
  (* an abbreviation is defined once among a file and the files it reads,
     also the definition of a predicate below its use_proved *)
  write "wd5.qda.md" "program \"v.repeat\";\npredicate \\A;\n";
  write "wd6.qda.md" "program \"v.repeat\";\ndefine \\A := 1 == 1;\n";
  write "wd7.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"wd5.qda.md\";\n\
     use_proved \"wd6.qda.md\";\n\
     assert z:\n\
    \  \\A;\n\
     define \\A := 1 == 0;\n";
  parse_fails
    "a predicate defined here, below its use_proved, and in a file read"
    "wd7.qda.md";
  write "wd7.qda.md"
    "program \"v.repeat\";\nuse_proved \"wd6.qda.md\";\ndefine \\A := 1 == 0;\n";
  parse_fails "an abbreviation defined here and in a file read" "wd7.qda.md";
  (* a predicate is declared once among a file and the files it reads *)
  write "wd8.qda.md"
    "program \"v.repeat\";\npredicate \\A;\nassume a8:\n  \\A;\n";
  write "wd7.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"wd5.qda.md\";\n\
     use_proved \"wd8.qda.md\";\n\
     assert z:\n\
    \  TRUE;\n";
  parse_fails "a predicate declared in two files read" "wd7.qda.md";
  write "wd7.qda.md"
    "program \"v.repeat\";\n\
     use_proved \"wd5.qda.md\";\n\
     use_proved \"wd8.qda.md\";\n\
     define \\A := 1 == 1;\n";
  parse_fails "a predicate declared in two files read and defined here"
    "wd7.qda.md";
  write "wd7.qda.md"
    "program \"v.repeat\";\npredicate \\A;\nuse_proved \"wd5.qda.md\";\n";
  parse_fails "a predicate declared here and in a file read" "wd7.qda.md";
  write "wd7.qda.md"
    "program \"v.repeat\";\nuse_proved \"wd5.qda.md\";\npredicate \\A;\n";
  parse_fails "a predicate declared in a file read and here" "wd7.qda.md";
  (* an error in the definition of a predicate of a file read is reported
     where the definition stands *)
  List.iter
    (fun (what, def) ->
      write "wd7.qda.md"
        ("program \"v.repeat\";\nuse_proved \"w3.qda.md\";\n" ^ def
       ^ "assert a by q:\n  TRUE;\n");
      let at = Filename.concat dir "wd7.qda.md:6: " in
      match Parse.parse_input_file (Filename.concat dir "wd7.qda.md") with
      | _ -> report false what "accepted"
      | exception Parse.Parse_error m ->
          report (String.starts_with ~prefix:at m) what ("rejected (" ^ m ^ ")"))
    [
      ( "a predicate defined by &tar == x: the error at the definition",
        "define \\Q(x) := &tar == x;\n" );
      ( "a predicate defined by a relation: the error at the definition",
        "define \\Q(r) := <r> TRUE;\n" );
    ];
  (* a predicate without arguments, and the solver's name of a predicate *)
  write "vf.qda.md"
    "program \"v.repeat\";\n\
     predicate \\P;\n\
     assume p:\n\
    \  \\P;\n\
     assert q by p:\n\
    \  \\P || y == 1;\n";
  report
    (match Parse.parse_input_file (Filename.concat dir "vf.qda.md") with
    | i -> (
        i.predicates = [ ("\\P", 0) ]
        &&
        match goal_of "vf.qda.md" "q" with
        | Some g ->
            g.gform = Or (Pred ("\\P", []), Cmp (Eq, Var ("y", Num 0), Num 1))
        | None -> false)
    | exception _ -> false)
    "a predicate without arguments" "";
  let saved = !Smt.predicates in
  Smt.predicates := [ ("\\P", 0) ];
  report
    (Smt.valid [ Pred ("\\P", []) ] [ Pred ("\\P", []) ]
    && not (Smt.valid [] [ Pred ("\\P", []) ]))
    "the solver: a predicate without arguments" "";
  Smt.predicates := saved;
  (* logic variables named like symbols of the solver (a Z3 error would be
     a warning, fatal here) *)
  report
    (List.for_all
       (fun k -> Smt.valid [ Cmp (Eq, LV k, Num 1) ] [ Cmp (Le, LV k, Num 1) ])
       [ "perm"; "pw"; "pwinv"; "select"; "store"; "true"; "and"; "abs"; "div" ])
    "the solver: logic variables named like its own symbols" "";
  List.iter
    (fun n -> Sys.remove (Filename.concat dir n))
    [
      "v.repeat";
      "vc.qda.md";
      "va.qda.md";
      "vd.qda.md";
      "vb.qda.md";
      "ve.qda.md";
      "vu.qda.md";
      "vv.qda.md";
      "vf.qda.md";
      "w0.qda.md";
      "w1.qda.md";
      "w2.qda.md";
      "w3.qda.md";
      "w4.qda.md";
      "wd1.qda.md";
      "wd2.qda.md";
      "wd3.qda.md";
      "wd4.qda.md";
      "wd5.qda.md";
      "wd6.qda.md";
      "wd7.qda.md";
      "wd8.qda.md";
    ];
  (* cyclist qda run: the integers of the interpreter have 63 bits, those of
     the calculus are unbounded; a value outside ends the run *)
  let prog = Parse.parse_program_string "fn M(y)\n  0 y = y + 1\n" in
  let tar0 =
    match Program.find_proc_by_name prog "M" with Some p -> p.id | None -> -1
  in
  let nu_eps = { Exec.arrays = Exec.SM.empty; default = (fun _ _ -> 0) } in
  let run y =
    Exec.run prog ~tar0 ~nu_eps ~seed:(fun w x _ ->
        if w = [ L 0 ] && x = "y" then y else 0)
  in
  report
    (match run max_int with _ -> false | exception Exec.Overflow _ -> true)
    "run: an integer overflow ends the run" "";
  report
    (match run 41 with ex -> ex.terminated | exception _ -> false)
    "run: without an overflow, the run returns" "";
  List.iter
    (fun n -> Sys.remove (Filename.concat dir n))
    [
      "s.qda.md";
      "p.repeat";
      "a.qda.md";
      "b.qda.md";
      "c.qda.md";
      "d.qda.md";
      "e.qda.md";
      "q.repeat";
      "q.qda.md";
      "r.qda.md";
      "l1.repeat";
      "l2.repeat";
      "l3.repeat";
      "lc.repeat";
      "lw.repeat";
      "ld.repeat";
      "lp.repeat";
      "lq.repeat";
      "lr.repeat";
      "ly.repeat";
      "lz.repeat";
      "pm.qda.md";
      "pt.qda.md";
      "pu.qda.md";
      "pr1.qda.md";
      "pr2.qda.md";
      "pv.qda.md";
      "pw.qda.md";
      "px.qda.md";
      "py.qda.md";
    ];
  Unix.rmdir dir;

  (* constants are folded only where OCaml's integers compute exactly:
     max_int + 1 < 0 is not a tautology *)
  let big = Lab (eps, Cmp (Lt, Add (Num max_int, Num 1), Num 0)) in
  report
    (norm_sf big <> Lab (eps, Tru))
    "max_int + 1 < 0 is not folded"
    (string_of_sf (norm_sf big));
  let big = Lab (eps, Cmp (Lt, Mul (Num 3037000500, Num 3037000500), Num 0)) in
  report
    (norm_sf big <> Lab (eps, Tru))
    "3037000500 * 3037000500 < 0 is not folded"
    (string_of_sf (norm_sf big));
  let dm =
    List.for_all
      (fun (x, y, q, r) -> Ast.ediv x y = q && Ast.emod x y = r)
      [
        (-7, 2, -4, 1);
        (7, -2, -3, 1);
        (-7, -2, 4, 1);
        (7, 2, 3, 1);
        (max_int, -1, -max_int, 0);
        (max_int - 1, max_int, 0, max_int - 1);
      ]
  in
  report dm "Euclidean division and remainder" "";

  (* subst: the thread pairs follow the substitution of logic variables, so
     a swap of j and k gives no progress pair from j < k to k < j *)
  let le a b = Lab (eps, Cmp (Le, a, b))
  and lt a b = Lab (eps, Cmp (Lt, a, b)) in
  let k = LV "k" and j = LV "j" in
  let c = Seq.mk [ le (Num 0) k; le (Num 0) j; lt j k ] [] in
  let p = Seq.mk [ le (Num 0) k; le (Num 0) j; lt k j ] [] in
  let swap = [ ("k", j); ("j", k) ] in
  let cut s f =
    let a = K.cut s f in
    match a.K.prems with
    | [ (p1, _, _); (p2, _, _) ] -> (a, p1, p2)
    | _ -> assert false
  in
  let a1, c1, _ = cut c (lt j k) and a2, p1, _ = cut p (lt k j) in
  let module KD = K.Derivation in
  let root =
    KD.with_label "C"
      (KD.rule c a1
         [
           KD.axiom c1 (K.id c1);
           KD.rule c
             (K.subst c p ~st:[] ~lv:swap)
             [
               KD.rule p a2
                 [
                   KD.axiom p1 (K.id p1);
                   KD.rule p (K.subst p c ~st:[] ~lv:swap) [ KD.bud c "C" ];
                 ];
             ];
         ])
  in
  report
    (not (KD.check root))
    "cycle through a swap of logic variables (0 <= j < k) rejected" "";

  (* the names of bound variables cannot be brought in: exists k. forall m.
     m <= k with the witness _b1 would capture it *)
  let f =
    norm_sf (Lab (eps, ExI ("k", AllI ("m", Cmp (Le, LV "m", LV "k")))))
  in
  rejects "exists-k-R with the name of a bound variable" (fun () ->
      K.term_witness (Seq.mk [] [ f ]) f (LV "_b1"));
  rejects "cut with the name of a bound variable" (fun () ->
      K.cut (Seq.mk [] []) (le (LV "_b0") (Num 0)));
  rejects "subst with the name of a bound variable" (fun () ->
      let c = Seq.mk [ le (LV "_b0") (Num 0) ] [] in
      K.subst c
        (Seq.mk [ le (LV "k") (Num 0) ] [])
        ~st:[]
        ~lv:[ ("k", LV "_b0") ]);

  if !failures > 0 then (
    Printf.printf "%d test(s) failed\n" !failures;
    exit 1)
