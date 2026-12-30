(** The cyclic tableau for the modal part of QDA: the modalities over paths,
    with stars, and named states. It makes all cycles of every proof. It knows
    nothing about programs: this is left to a theory. The other provers are
    built on it: [Iteration_prover] and [Contract_prover] are this tableau with
    the program as its theory, and [Assertion_prover] uses it without the
    program ([Basic_assertions.values]). *)

open Ast

(** {1 The theory} *)

type smaller = (term * term * bool) list
(** Values that get smaller on the way to a new node: (t, t', strict) if t'
    there is smaller than t here, or at least not larger. Both are not negative.
*)

(** The moments at which the theory may add facts. *)
type moment =
  | Node of st * (st -> smaller -> Seq.t -> Deriv.t option)
      (** at a new node m; a fact about a state below can be proved there, at a
          new node or by a link: this function does it *)
  | Exists of sf  (** Q(m.w), a state that the goal names: does it hold? *)
  | Leave of st  (** before the step from m *)
  | Enter of st * st  (** before the step from m to u *)
  | Frame of st
      (** at m, once, when no rule applies there any more: facts about m, now
          that it may be known as a frame of a procedure (@m &tar == F) *)

type theory = {
  owns : form -> bool;
  add : moment -> Seq.t -> (Seq.t -> Deriv.t option) -> Deriv.t option;
  prove : Seq.t -> Deriv.t option;
  modal : bool;
}
(** What is not modal logic is left to a theory, as in an SMT solver.
    - [owns f]: f is not split into cases, as the theory handles it;
    - [add]: facts that the theory proves, added to a sequent;
    - [prove]: the proof of a sequent by the theory;
    - [modal]: the theory opens modalities itself. It is asked as soon as no
      goal about iterations is left. Otherwise the tableau opens them, and the
      theory is asked where no step of the tableau proves the sequent. *)

(** {1 The search} *)

val prover : theory -> st -> Seq.t -> Deriv.t option
(** [prover th] proves sequents at a state, with the theory [th]. Nodes that are
    completely proved are kept from one sequent to the next. *)

(** {1 For a theory: what a sequent says} *)

type side = L | R

val known : Seq.t -> st list
(** The states x with Q(x), and the positions x in t.r. *)

val positions : Seq.t -> (st * st * rel) list
val is_prefix : letter list -> letter list -> bool

val under : Seq.t -> st -> st -> bool
(** [under s u t]: t is u, or below it. *)

val box_step :
  Seq.t -> sf -> st -> rel -> (sf * (Seq.t -> Deriv.t option)) option
(** [box_step s f u e]: what [r]p (or forall[r] z. p) [f] at t says of the state
    u that the step e reaches from t: [r']p at u, r' the derivative of r by e;
    with the proof of a sequent that has it in the succedent. *)

val local : Seq.t -> st -> Seq.t
(** [local s m]: the part of s that a question to the theory at m is about: the
    formulas about m and the states below, the memberships from there, and the
    rigid formulas whose states are all there. *)

val values : Seq.t -> term list
(** The values t with 0 <= t. *)

val has_goal : owns:(form -> bool) -> side -> form -> bool
(** There is a goal about iterations in a formula on this side, or in what is to
    be proved. *)

val goal_left : owns:(form -> bool) -> Seq.t -> bool

val fresh : string -> string
(** A new name. *)
