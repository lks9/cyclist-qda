(* What is proved or assumed so far: the lemmas, and what each assertion of the
   file is used for (see lemmas.mli). *)

open Ast
open Proof_helpers
module K = Derived
module D = Deriv
module FS = Seq.FS

type origin = Basic of D.t | Cyclic of D.t | Assumed

type lemma = {
  name : string;
  seq : Seq.t;
  origin : origin;
  hyps : (string * (string * st) list) list;
      (** the lemmas that give hypotheses *)
}

let proved : (string, lemma) Hashtbl.t = Hashtbl.create 64
let find name = Hashtbl.find_opt proved name

let register ?(hyps = []) ?root name seq origin =
  (match origin with
  | Basic d | Cyclic d ->
      if not (Seq.equal seq d.D.seq) then
        failwith ("register " ^ name ^ ": the derivation is of another sequent");
      D.register_lemma ?root name d
  | Assumed -> K.assume_lemma name seq);
  (match origin with
  | Cyclic d when D.uses_program d ->
      Warn.report "%s: a program rule in a cyclic proof" name
  | _ -> ());
  Hashtbl.replace proved name { name; seq; origin; hyps }

let register_cyclic ?root name (d : D.t) =
  D.check d
  &&
  match register ?root name d.seq (Cyclic d) with
  | () -> true
  | exception D.Mismatch m ->
      Warn.report "%s" m;
      false

let wv = "_w"
let general f = Seq.mk [ mkQ (sv wv) ] [ lab (sv wv) f ]

(** Apply lemmas without antecedent-requirements that add one formula each. *)
let rec add_hypotheses (s : Seq.t) (ls : (string * (string * st) list) list)
    (k : Seq.t -> D.t option) : D.t option =
  match ls with
  | [] -> k s
  | (n, eta) :: rest -> (
      match try_ (fun () -> K.lemma s n ~st:eta ~lv:[]) with
      | Some ([ p ], mk) -> (
          match add_hypotheses p rest k with
          | Some d -> Some (mk [ d ])
          | None -> None)
      | Some ([], mk) -> Some (mk [])
      | _ -> add_hypotheses s rest k)

(** Apply a lemma under a substitution, adding its hypotheses first. *)
let apply (s : Seq.t) name eta (k : Seq.t list -> D.t list option) : D.t option
    =
  let l = Hashtbl.find proved name in
  let hyps =
    List.map
      (fun (n, e) -> (n, List.map (fun (x, t) -> (x, subst_st_st eta [] t)) e))
      l.hyps
  in
  add_hypotheses s hyps (fun s' ->
      match try_ (fun () -> K.lemma s' name ~st:eta ~lv:[]) with
      | Some (ps, mk) -> (
          match k ps with Some ds -> Some (mk ds) | None -> None)
      | None -> None)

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
              (match l.origin with
              | Basic d' | Cyclic d' -> visit d'
              | Assumed -> ());
              out := l :: !out
          | None -> ()))
      (D.lemmas_used d)
  in
  visit d;
  List.rev !out

(* ------------------------------------------------------------------------- *)
(* What an assertion is used for                                             *)
(* ------------------------------------------------------------------------- *)

type contract = { cname : string; cproc : int option; cself : bool }
type about = { name : string; proc : int; form : form }

let all_assertions : (string * int option) list ref = ref []
let all_contracts : contract list ref = ref []
let all_invariants : about list ref = ref []
let all_variants : about list ref = ref []
let all_specifications : (string * Plan.body_spec) list ref = ref []

(** The assumptions and assertions the current proof may use (itself and those
    its by names); None: all. *)
let only : string list option ref = ref None

(* the assumption or assertion each of these lists names comes from *)
let source_of : (string, string) Hashtbl.t = Hashtbl.create 64

let allowed n =
  match !only with
  | None -> true
  | Some l ->
      List.mem (Option.value (Hashtbl.find_opt source_of n) ~default:n) l

let assertions () = List.filter (fun (n, _) -> allowed n) !all_assertions
let contracts () = List.filter (fun c -> allowed c.cname) !all_contracts

let invariants () =
  List.filter (fun (a : about) -> allowed a.name) !all_invariants

let variants () = List.filter (fun (a : about) -> allowed a.name) !all_variants

let specifications () =
  List.filter (fun (n, _) -> allowed n) !all_specifications

let specification id =
  List.find_opt
    (fun (_, (b : Plan.body_spec)) -> b.bproc = id)
    (specifications ())

let rec about_return f =
  let rec ret = function
    | RLet Hash -> true
    | RSeq (a, b) | RAlt (a, b) -> ret a || ret b
    | _ -> false
  in
  match f with
  | Box (r, g) | AllB (r, _, g) | Dia (r, g) | ExB (r, _, g) ->
      ret r || about_return g
  | Not g | At (_, g) | ExI (_, g) | AllI (_, g) -> about_return g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) ->
      about_return a || about_return b
  | _ -> false

(** A contract about frames of another procedure below (exists<0> e.
    [alpha](&tar == G -> ...), G not the procedure of the frame): it does not
    summarize the frame and only adds facts, also at a frame of its own
    procedure (as rangeBound in
    examples/qda/modularity/count_compositions/fold_range.qda.md). *)
let about_below (f : form) =
  match f with
  | Imp (a, (ExB (RLet (L 0), _, Box (_, Imp (ga, _))) | Box (_, Imp (ga, _))))
    -> (
      match (Plan.pre_proc a, Plan.pre_proc ga) with
      | Some p, Some g -> p <> g
      | _ -> false)
  | _ -> false

let add_assertion ?source name f ~call =
  let source = Option.value source ~default:name in
  let add l x = l := !l @ [ x ] in
  Hashtbl.replace source_of name source;
  Hashtbl.replace source_of call source;
  let proc = match f with Imp (a, _) -> Plan.pre_proc a | _ -> None in
  let iterations = Plan.about_iterations f in
  add all_assertions (name, proc);
  Option.iter
    (fun b -> add all_specifications (name, b))
    (Plan.body_spec_of !K.prog f);
  match (proc, f) with
  | Some p, Imp (_, psi) ->
      let about = { name; proc = p; form = f } in
      if Plan.is_variant f then add all_variants about;
      if Plan.about_iterations psi && not (about_return psi) then
        add all_invariants about;
      (* what says how the frame ends would hide its body *)
      let cself =
        about_below f
        || not (iterations || Symex_prover.has_dia ~ending:true psi)
      in
      add all_contracts { cname = call; cproc = proc; cself }
  | _ ->
      if not iterations then
        add all_contracts { cname = call; cproc = None; cself = true }
