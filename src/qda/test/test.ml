(* Tests of the kernel (src/qda/kernel.ml): the schemas of the derived rules
   are checked, and unsound schemas, derivations and instances are
   rejected. Run with "dune test". *)

open Qda
open Ast
module K = Kernel
module D = Derived

let failures = ref 0

let report ok what msg =
  Printf.printf "%s  %s%s\n" (if ok then "ok  " else "FAIL") what (if msg = "" then "" else ": " ^ msg);
  if not ok then incr failures

let accepts what f = match f () with _ -> report true what "" | exception K.Inapplicable m -> report false what m

let rejects what f =
  match f () with
  | _ -> report false what "accepted"
  | exception K.Inapplicable m -> report true what ("rejected (" ^ m ^ ")")
  | exception Deriv.Mismatch m -> report true what ("rejected (" ^ m ^ ")")

let x = sv "x"
let y = sv "y"
let a = Lab (eps, Cmp (Le, LV "k", Num 0))  (* a rigid formula *)
let b = Lab (eps, Cmp (Le, LV "k", Num 1))
let px = Lab (x, Cmp (Le, Var ("i", Num 0), Num 0))  (* @x i <= 0 *)

let () =
  accepts "every derived rule of fixed shape has a checked schema" (fun () -> ignore (D.check_fixed ()));

  (* the lemma rule: a conclusion of the lemma that is in Gamma but not in
     Delta still gives a premise (the conclusion itself); before, this
     premise was dropped and the sequent closed *)
  K.register_lemma "L" (Seq.mk [] [ a ]);
  let s = Seq.mk [ a ] [ b ] in
  accepts "lemma rule with its conclusion in Gamma" (fun () ->
      let app = D.lemma s "L" ~st:[] ~lv:[] in
      match app.prems with
      | [ (p, _, _) ] when Seq.equal p s -> ()
      | _ -> K.fail "the premise is not the conclusion");
  rejects "the old lemma rule (no premise) as a schema without premises" (fun () ->
      let d = K.meta_sf "?D0" in
      K.make_schema "bad lemma" ~conc:(Seq.mk [ d ] []) ~prems:[]
        (D.cut_ d (D.leaf (Seq.mk [ d ] [ d ])) (fun _ -> K.POpen 0) (Seq.mk [ d ] [])));
  rejects "the old lemma rule as a leaf closed by the lemma" (fun () ->
      let d = K.meta_sf "?D0" in
      let sc = K.make_schema "bad lemma" ~conc:(Seq.mk [ d ] []) ~prems:[] K.PLeaf in
      let e = { K.no_inst with i_sf = [ ("?D0", a) ] } in
      K.apply sc e s [ K.lemma_ax s "L" ~st:[] ~lv:[] ]);

  (* derivations of schemas *)
  rejects "a rule applied to another node" (fun () ->
      let c = Seq.mk [ a ] [] in
      K.make_schema "bad" ~conc:c ~prems:[] (K.PRule (K.id (Seq.mk [ a ] [ a ]), [])));
  rejects "an open leaf that is not a premise (\\/L with one premise)" (fun () ->
      let t = sv "?t" and p = Meta ("?P", [], []) and q = Meta ("?Q", [], []) in
      let f = K.lab t (Or (p, q)) and n = K.lab t (Not p) in
      let pa = Seq.mk [ K.lab t p ] [] in
      K.make_schema "bad \\/L" ~conc:(Seq.mk [ f ] []) ~prems:[ pa ]
        (D.unf f (D.impl (D.defn f) (D.unf n (D.impr (D.defn n) (D.prem 0 pa))) (fun _ -> K.POpen 0)) (Seq.mk [ f ] [])));
  rejects "a derived rule inside a schema" (fun () ->
      let s = Seq.mk [ Lab (x, Or (Cmp (Le, Var ("i", Num 0), Num 0), Cmp (Le, Var ("j", Num 0), Num 0))) ] [] in
      let app = D.prop_l s (List.hd (Seq.ante s)) in
      K.make_schema "nested" ~conc:s ~prems:(List.map (fun (p, _, _) -> p) app.prems) (K.PRule (app, [ K.POpen 0; K.POpen 1 ])));
  rejects "subst inside a schema" (fun () ->
      let p = Seq.mk [ Lab (sv "?u", Meta ("?P", [], [])) ] [] in
      let c = Seq.subst ~st:[ ("?u", sv "?v") ] p in
      K.make_schema "subst" ~conc:c ~prems:[ p ] (K.PRule (K.subst c p ~st:[ ("?u", sv "?v") ] ~lv:[], [ K.POpen 0 ])));

  (* instances *)
  let box = Lab (x, Box (RStar (RLet Dollar), Cmp (Le, Var ("i", Num 0), Num 0))) in
  let s_box = Seq.mk [ Lab (y, Tru); Seq.true_sf ] [ box ] in
  let s_box = Seq.add_ante [ px ] s_box in
  let sc_box = D.binder_r_schema "[alpha]R" (RStar (RLet Dollar)) in
  let e_box r =
    { K.no_inst with i_st = [ ("?t", x); ("?r", r) ]; i_rl = [ ("?R", RStar (RLet Dollar)) ]; i_fm = [ ("?P", ([], [], Cmp (Le, Var ("i", Num 0), Num 0))) ] }
  in
  accepts "[alpha]R with a fresh eigenvariable" (fun () -> K.apply sc_box (e_box (sv "z")) s_box []);
  rejects "[alpha]R with an eigenvariable that is not fresh" (fun () -> K.apply sc_box (e_box x) s_box []);
  rejects "[alpha]R with an eigenvariable instantiated by a state term" (fun () -> K.apply sc_box (e_box (x +/ L 0)) s_box []);
  let all = Lab (x, AllI ("_b0", Cmp (Le, LV "_b0", Var ("i", Num 0)))) in
  let s_all = Seq.mk [ all ] [] in
  let e_all t = { K.no_inst with i_st = [ ("?t", x) ]; i_lv = [ ("?n", t) ]; i_fm = [ ("?P", ([], [ "_b0" ], Cmp (Le, LV "_b0", Var ("i", Num 0)))) ] } in
  accepts "forall-k-L with a rigid witness" (fun () -> K.apply (D.forall_k_l_schema ()) (e_all (Loc (x, "j", Num 0))) s_all []);
  rejects "forall-k-L with a witness that is not rigid" (fun () -> K.apply (D.forall_k_l_schema ()) (e_all (Var ("j", Num 0))) s_all []);
  rejects "/\\L in a sequent without the conjunction" (fun () ->
      K.apply (D.prop_schema "/\\L") (D.inst_pq x (Cmp (Le, Var ("i", Num 0), Num 0)) (Cmp (Le, Var ("j", Num 0), Num 0))) (Seq.mk [ px ] []) []);
  rejects "an instance whose values contain schema names" (fun () ->
      K.apply (D.prop_schema "!R") (D.inst_pq (sv "?u") (Cmp (Le, Var ("i", Num 0), Num 0)) Tru) (Seq.mk [] [ Lab (sv "u", Not (Cmp (Le, Var ("i", Num 0), Num 0))) ]) []);

  (* derivations *)
  rejects "a derivation node with an application of another sequent" (fun () -> Deriv.rule (Seq.mk [ b ] [ a ]) (K.id (Seq.mk [ a ] [ a ])) []);
  rejects "registering a lemma without a proof" (fun () -> Deriv.register_lemma "M" (Deriv.open_ (Seq.mk [] [ a ])));

  (* positional arguments &n (Program.positional): F calls the undeclared
     7 and then G; G assigns its parameter *)
  K.prog :=
    Parse.parse_program_string
      "const F = 1\nconst G = 2\nfn F(a, r)\n  0 call 7(a, ref r)\n  1 call G(ref r)\n  2 done\nfn G(p)\n  0 p = 5\n  1 done\n";
  let t = sv "t" in
  let t0 = t +/ L 0 and t1 = t +/ L 1 in
  let base = [ K.tar_eq t 1; K.tar_eq t0 7; K.tar_eq t1 2; mkQ t0; mkQ (t0 +/ Hash); mkQ t1; mkQ (t1 +/ L 0); mkQ (t1 +/ L 0 +/ L 0) ] in
  let s_pos = Seq.mk base [] in
  let check what expected got =
    report (got = expected) what
      (match got with Some d -> "got " ^ string_of_des d | None -> "got nothing")
  in
  check "&1 of unknown code at its call is the first argument" (Some (DAt (t0, "a"))) (K.keep_repl s_pos (t0 +/ L 0) "&1");
  check "&3 of a call with two arguments is not determined" None (K.keep_repl s_pos (t0 +/ L 0) "&3");
  check "the second argument by reference gets &2 of unknown code at the return"
    (Some (DAt (t0 +/ Hash, "&2"))) (K.keep_repl s_pos t1 "r");
  check "&1 in a frame of G is its parameter p (changed by p = 5)"
    (Some (DUpd (DAt (t1 +/ L 0, "p"), Num 0, Num 5))) (K.keep_repl s_pos (t1 +/ L 1) "&1");
  check "&1 at the entry of G is the first argument" (Some (DAt (t1, "r"))) (K.keep_repl s_pos (t1 +/ L 0) "&1");

  if !failures > 0 then (
    Printf.printf "%d test(s) failed\n" !failures;
    exit 1)
