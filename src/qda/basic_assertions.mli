(** Basic dependent assertions: the questions about the program. Each is weakened
    to the formulas that matter, gets the contracts of the procedures called as
    hypotheses, and is proved by [Symex_prover], without cycles. It is then a lemma, and
    the derivation returned uses this lemma instead of program rules. *)

open Ast

(** Proves a sequent by one such question.
    - [focus]: only these formulas on the right;
    - [label]: a part of the name of the lemma;
    - [hyps]: the contracts that are allowed as hypotheses (default: all);
    - [no_reentry]: the procedures that are not entered again inside a frame of
      theirs ([Symex_prover.prove]). *)
val prove :
  ?focus:sf list -> ?label:string -> ?hyps:Lemmas.contract list -> ?no_reentry:int list -> Seq.t -> Deriv.t option

(** The same, with the contracts or else without any: a contract hides the body,
    where the goal may be. *)
val ask : ?hyps:Lemmas.contract list -> Seq.t -> Deriv.t option

(** The same for a sequent that is not opened yet: one question for each part of
    the goal, where exists<w> gets the state named by w. *)
val question : ?hyps:Lemmas.contract list -> Seq.t -> Deriv.t option

(** Proves exactly this sequent as a lemma; its name. *)
val prove_named : ?hyps:Lemmas.contract list -> ?no_reentry:int list -> label:string -> Seq.t -> string option

(** Adds Q(x): by the states below, or else by a question. *)
val known_state : ?hyps:Lemmas.contract list -> st -> Seq.t -> (Seq.t -> Deriv.t option) -> Deriv.t option

(** The theory of the tableau without the program: only the values at the states
    known ([Symex_prover.at_known_states]). *)
val values : Cyclic_tableau.theory

(** A new name for a lemma about the assertion being proved. *)
val new_name : string -> string

(** For --stats. *)
val statistics : unit -> string

(** The counters of [statistics], read and added (for --jobs: those of the
    jobs). *)
val counters : unit -> int * int * int * int * float

val add_counters : int * int * int * int * float -> unit
