(** What is proved or assumed so far: the lemmas, and what each assertion of the
    file is used for. *)

open Ast

(** {1 Lemmas} *)

(** A basic dependent assertion, proved by [Symex_prover]; a proof without
    program rules, which may have cycles; or an assumption of the file. *)
type origin = Basic of Deriv.t | Cyclic of Deriv.t | Assumed

type lemma = {
  name : string;
  seq : Seq.t;
  origin : origin;
  hyps : (string * (string * st) list) list;
      (** the lemmas that give hypotheses *)
}

val register :
  ?hyps:(string * (string * st) list) list ->
  ?root:bool ->
  string ->
  Seq.t ->
  origin ->
  unit
(** Warns if a cyclic proof uses a program rule: it is correct, but the cyclic
    prover should leave these to [Symex_prover]. *)

val find : string -> lemma option

val register_cyclic : ?root:bool -> string -> Deriv.t -> bool
(** Registers a derivation if it is correct; false if not. [root]: the proof of
    the assertion being proved (Kernel.register_lemma). *)

val add_hypotheses :
  Seq.t ->
  (string * (string * st) list) list ->
  (Seq.t -> Deriv.t option) ->
  Deriv.t option
(** Adds lemmas without antecedent, each under a substitution, on the left. *)

val apply :
  Seq.t ->
  string ->
  (string * st) list ->
  (Seq.t list -> Deriv.t list option) ->
  Deriv.t option
(** Applies a lemma under a substitution, adding its hypotheses first. *)

val dependencies : Deriv.t -> lemma list
(** The lemmas a derivation depends on, transitively, each before the
    derivations that use it. *)

(** {1 What an assertion is used for} *)

val wv : string
(** The frame of an assertion. *)

val general : form -> Seq.t
(** Q(w) => \@w f: the assertion f at any frame w. *)

type contract = { cname : string; cproc : int option; cself : bool }
(** A contract => \@w f of a procedure: a hypothesis at its calls. [cself]: also
    at the frames of the procedure itself, if it does not say how the frame ends
    (as variant assertions and contracts of the frames below): it only adds
    facts, and the body is still executed. Without [cproc]: at all frames, for
    an assertion that names no procedure. *)

type about = { name : string; proc : int; form : form }
(** An assertion about a procedure. *)

val add_assertion : ?source:string -> string -> form -> call:string -> unit
(** The assertion f is proved or assumed, as the lemma [name]; [call] is the
    lemma => \@w f, or also [name]. From now on it is used as a contract, an
    invariant, a variant, or a body specification, or as several of them.
    [source]: the assumption or assertion it is a part of (default [name]). *)

val only : string list option ref
(** The assumptions and assertions that the lists below give: with [Some l],
    only the parts of those in [l] (the current assertion and the assumptions
    and assertions its by names); [None]: all. *)

val assertions : unit -> (string * int option) list
(** The assertions proved or assumed, with the procedure that they are about, if
    any; without those proved by logic from others: what follows from them,
    follows from the others. *)

val contracts : unit -> contract list

val invariants : unit -> about list
(** Those about the iterations of a procedure. What holds when a loop returns
    ([#]p), is not one of them, but a contract. *)

val variants : unit -> about list
val specifications : unit -> (string * Plan.body_spec) list
val specification : int -> (string * Plan.body_spec) option
