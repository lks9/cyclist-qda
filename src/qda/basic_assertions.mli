(** Basic dependent assertions: the questions about the program. Each is
    weakened to the formulas that matter, gets the contracts of the procedures
    called as hypotheses, and is proved by [Symex_prover], without cycles. It is
    then a lemma, and the derivation returned uses this lemma instead of program
    rules. *)

open Ast

val prove :
  ?focus:sf list ->
  ?label:string ->
  ?hyps:Lemmas.contract list ->
  ?no_reentry:int list ->
  Seq.t ->
  Deriv.t option
(** Proves a sequent by one such question.
    - [focus]: only these formulas on the right;
    - [label]: a part of the name of the lemma;
    - [hyps]: the contracts that are allowed as hypotheses (default: all);
    - [no_reentry]: the procedures that are not entered again inside a frame of
      theirs ([Symex_prover.prove]). *)

val ask :
  ?hyps:Lemmas.contract list -> ?no_reentry:int list -> Seq.t -> Deriv.t option
(** The same, with the contracts or else without any: a contract hides the body,
    where the goal may be. *)

val question : ?hyps:Lemmas.contract list -> Seq.t -> Deriv.t option
(** The same for a sequent that is not opened yet: one question for each part of
    the goal, where exists<w> gets the state named by w. *)

val prove_named :
  ?hyps:Lemmas.contract list ->
  ?no_reentry:int list ->
  label:string ->
  Seq.t ->
  string option
(** Proves exactly this sequent as a lemma; its name. *)

val known_state :
  ?hyps:Lemmas.contract list ->
  st ->
  Seq.t ->
  (Seq.t -> Deriv.t option) ->
  Deriv.t option
(** Adds Q(x): by the states below, or else by a question. *)

val values : Modal_prover.theory
(** The theory of the tableau without the program: only the values at the states
    known ([Symex_prover.at_known_states]). *)

val new_name : string -> string
(** A new name for a lemma about the assertion being proved. *)

val statistics : unit -> string
(** For --stats. *)

val counters : unit -> int * int * int * int * float
(** The counters of [statistics], read and added (for --jobs: those of the
    jobs). *)

val add_counters : int * int * int * int * float -> unit
