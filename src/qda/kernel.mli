(** The rules of the calculus: the primitive rules (Figs. 1-2 of Graetz 2027),
    two derived rules with a proof by hand (in-eps-L on every occurrence;
    re*, arith), and the schemas of the other derived rules
    with their instances (see kernel.ml and doc/qda/calculus.md).

    A rule application ([app]) can only be made here: its type is private.
    So every derivation of [Deriv], and every lemma, consists of
    applications of these rules.

    References are those of doc/qda/README.md. *)

(** A rule does not apply (a side condition fails). *)
exception Inapplicable of string

val fail : ('a, unit, string, 'b) format4 -> 'a

type kind = Logical | Program | Lemma of string

type prem = Seq.t * Generic.Tagpairs.t * Generic.Tagpairs.t

type app = private {
  conc : Seq.t;
  name : string;
  kind : kind;
  prems : prem list;
  nest : bool;
  eig : string list;
}

module FS = Seq.FS

val prog : Program.program ref

type lemma = private { lname : string; lseq : Seq.t; lrests : string list }

(** Register an assumption of the input (assume name: phi) as a lemma
    without proof: trusted, like the program and the axioms. Results are
    relative to the assumptions; [assumptions] lists them. *)
val assume_lemma : string -> Seq.t -> unit

val assumptions : string list ref

val find_lemma : string -> lemma option

(** The assertion being proved, and the assumptions and assertions it names
    (by): [lemma] applies only a lemma that rests on these, and only the
    proof of this assertion is registered as resting on itself. None: no
    assertion is being proved, any lemma is applied. *)
val proving : (string * string list) option ref

val require_ante : Seq.t -> FS.elt -> string -> unit

val require_succ : Seq.t -> FS.elt -> string -> unit

val nonrigid : Ast.sf -> bool

val fresh_in : Seq.t -> string -> bool

val fresh_lv_in : Seq.t -> string -> bool

val id : Seq.t -> app

val mem_empty_l : Seq.t -> app

val nom : Seq.t -> Ast.sf -> app

val mem_any_star : Seq.t -> Ast.sf -> Ast.sf -> app

val arith :
  ?hyps:Ast.form list -> ?goals:Ast.form list -> Seq.t -> app

val wk : Seq.t -> Seq.t -> app

val subst :
  Seq.t ->
  Seq.t ->
  st:(string * Ast.st) list -> lv:(string * Ast.term) list -> app

val cut : Seq.t -> Ast.sf -> app

val lab : Ast.st -> Ast.form -> Ast.sf

val imp_l : Seq.t -> FS.elt -> app

val imp_r : Seq.t -> FS.elt -> app

val definition : Ast.form -> Ast.form option

val unfold : Seq.t -> Ast.sf -> app

val binder_l : ?fresh:string -> Seq.t -> FS.elt -> app

val q_var : Seq.t -> string -> app

val witness_r : Seq.t -> FS.elt -> Ast.st -> app

val rigid_witness : Ast.term -> bool

val term_witness : Seq.t -> Ast.sf -> Ast.term -> app

val mem_l : ?fresh:string -> Seq.t -> FS.elt -> app

val star_l : ?fresh:string -> Seq.t -> FS.elt -> app

val prefix : Seq.t -> Ast.st -> Ast.st -> app

val parent : ?fresh:string -> Seq.t -> Ast.st -> app

val free : Seq.t -> app

val cancel : Seq.t -> FS.elt -> app

val mem_r :
  ?mu:Ast.st -> ?letter:Ast.letter -> Seq.t -> FS.elt -> app

(** The sequent of a proved lemma. *)
val lemma_seq : string -> Seq.t

(** A proved lemma: its sequent, without premises (instances by subst and
    wk, Deriv.lemma). *)
val lemma : Seq.t -> string -> app

val tar_of : Seq.t -> Ast.st -> int option

val cur_proc : Seq.t -> Ast.st -> Program.proc option

val tar_eq : Ast.st -> int -> Ast.sf



val cond_at : Ast.st -> int -> Ast.form -> Ast.sf

val ncond_at : Ast.st -> int -> Ast.form -> Ast.sf

val present : Seq.t -> Ast.sf -> bool

(** [Q(tau)] is in the succedent. *)
val succQ : Seq.t -> Ast.st -> bool

val split_last : Ast.st -> (Ast.st * Ast.letter) option

(** The return state tau.# of the frame tau, if Q(tau.#) is in the
    antecedent. *)
val return_of : Seq.t -> Ast.st -> Ast.st option

(** The frame tau of a return state tau.#. *)
val frame_of_return : Ast.st -> Ast.st option

(** The next state tau.b+ after the line b (a number or $) of a frame tau
    of F (Def. 2.3 of Graetz 2027). *)
val next_of : Program.proc -> Ast.st -> Ast.letter -> Ast.st

(** The state after line i of the frame tau: tau.i+ if the procedure of tau
    is known, tau.(i+1) otherwise. *)
val next_st : Seq.t -> Ast.st -> int -> Ast.st

(** The procedure called (or repeated) at line i. *)
val callee_at : Program.proc -> int -> int option

val step_forward : Seq.t -> Ast.st -> app

val return_ : Seq.t -> Ast.st -> app

val root : Seq.t -> app

val mem_any_l : Seq.t -> FS.elt -> app

(** in-inner-L (Fig. 2 of Graetz 2027): t' in t.inner splits into t' in t.i
    for the lines i < n_F of tar(t) = F. *)
val mem_inner_l : Seq.t -> FS.elt -> app

(** in-inner-R (Fig. 1 of Graetz 2027): t' in t.inner from t' in t.i for a
    number i. *)
val mem_inner_r : Seq.t -> FS.elt -> int -> app

val if_ : Seq.t -> Ast.st -> app

val pred_line : Seq.t -> Ast.st -> app

val pred_call : Seq.t -> Ast.st -> Ast.letter -> app

val tar_q : Seq.t -> Ast.st -> app

val pred_frame : Seq.t -> Ast.st -> app

val pred_return : Seq.t -> Ast.st -> int -> app

val closing : Seq.t -> app

val keep_repl : Seq.t -> Ast.st -> string -> Ast.des option

val rep : Seq.t -> FS.elt -> app

val keep_normalizer : Seq.t -> Ast.form -> Ast.form

val keep_norm : Seq.t -> Ast.form -> Ast.form

val keep_arith :
  ?hyps:Ast.form list ->
  ?goals:Ast.form list -> ?quick:bool -> Seq.t -> app

(** Derivations of schemas: a rule application with the derivations of its
    premises, a premise of the schema, or a leaf closed in each instance. *)
type pf = PRule of app * pf list | POpen of int | PLeaf

type schema = private {
  sname : string;
  sconc : Seq.t;
  sprems : Seq.t list;
  sleaves : Seq.t list;
  seigen_st : string list;
  seigen_lv : string list;
  skind : kind;  (** Program if the derivation uses a program rule *)
  spf : pf;
}

type inst = {
  i_st : (string * Ast.st) list;
  i_lv : (string * Ast.term) list;
  i_fm : (string * (string list * string list * Ast.form)) list;
  i_rl : (string * Ast.rel) list;
  i_sf : (string * Ast.sf) list;
}

val no_inst : inst

val is_meta_name : string -> bool

val meta_sf : string -> Ast.sf

val seq_metas : Seq.t -> string list

val is_meta_sf : Ast.sf -> bool

val seq_names : Seq.t -> string list

(** Check a derivation of a schema; raises [Inapplicable] if it is not one. *)
val make_schema :
  string -> conc:Seq.t -> prems:Seq.t list -> pf -> schema


val instance : schema -> inst -> Seq.t -> Seq.t list * Seq.t list

(** The instance of a schema in a sequent; the applications close its leaves
    (in the order of [instance]). *)
val apply : ?name:string -> schema -> inst -> Seq.t -> app list -> app

val string_of_schema : schema -> string

(** Derivations: trees of rule applications, with buds (leaves with a
    back-link to a companion) and open leaves. The type is private: a node
    is only made by [rule], which checks that the application is made for
    its sequent and that its premises are the sequents of the children. *)
module Derivation : sig
  exception Mismatch of string

  type t = private { seq : Seq.t; label : string option; step : step }

  and step = private
    | Open
    | Bud of string  (** back-link to the node with this label; equal sequents *)
    | Rule of app * t list

  val open_ : Seq.t -> t

  (** A node from a kernel application and the derivations of its premises. *)
  val rule : Seq.t -> app -> t list -> t

  val axiom : Seq.t -> app -> t
  val with_label : string -> t -> t
  val bud : Seq.t -> string -> t
  val backlinks : t -> int

  (** Replace every open leaf by [f seq] (which may be open again). *)
  val map_open : (Seq.t -> t) -> t -> t

  (** A derivation is a proof if it is closed and satisfies the global thread
      condition (checked by Cyclist). *)
  val check : t -> bool

  (** Register the sequent of a proof as a lemma for [lemma]; raises
      [Mismatch] if [check] fails. The only way to register a proved
      lemma. It rests on what the lemmas used in the proof rest on; with
      [root], the proof of the assertion being proved ([proving]), on
      itself, and only if the proof rests on nothing that it does not
      name. *)
  val register_lemma : ?root:bool -> string -> t -> unit
end
