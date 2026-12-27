(** A tableau for the modal part of QDA: the modalities over paths, with stars,
    and named states. It makes all cycles of a proof. It knows nothing about
    programs: this is left to a theory. *)

open Ast

(** {1 The theory} *)

(** Values that get smaller on the way to a new node: (t, t', strict) if t' there
    is smaller than t here, or at least not larger. Both are not negative. *)
type smaller = (term * term * bool) list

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

(** What is not modal logic is left to a theory, as in an SMT solver.
    - [owns f]: f is not split into cases, as the theory handles it;
    - [add]: facts that the theory proves, added to a sequent;
    - [prove]: the proof of a sequent by the theory;
    - [modal]: the theory opens modalities itself. It is asked as soon as no
      goal about iterations is left. Otherwise the tableau opens them, and the
      theory is asked where no step of the tableau proves the sequent. *)
type theory = {
  owns : form -> bool;
  add : moment -> Seq.t -> (Seq.t -> Deriv.t option) -> Deriv.t option;
  prove : Seq.t -> Deriv.t option;
  modal : bool;
}

(** {1 The search} *)

(** [prover th] proves sequents at a state, with the theory [th]. Nodes that are
    completely proved are kept from one sequent to the next. *)
val prover : theory -> st -> Seq.t -> Deriv.t option

(** {1 For a theory: what a sequent says} *)

type side = L | R

(** The states x with Q(x), and the positions x in t.r. *)
val known : Seq.t -> st list

val positions : Seq.t -> (st * st * rel) list
val is_prefix : letter list -> letter list -> bool

(** [under s u t]: t is u, or below it. *)
val under : Seq.t -> st -> st -> bool

(** The values t with 0 <= t. *)
val values : Seq.t -> term list

(** There is a goal about iterations in a formula on this side, or in what is
    to be proved. *)
val has_goal : owns:(form -> bool) -> side -> form -> bool

val goal_left : owns:(form -> bool) -> Seq.t -> bool

(** A new name. *)
val fresh : string -> string
