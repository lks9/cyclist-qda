(** The proof steps for an assertion, without a search of their own: its
    proof by logic from the assertions before it ([Cyclic_tableau] without
    the program), and what makes a proved or assumed assertion usable (its
    contract instances and parts, and the root form). Which attempt comes
    when is decided by [Prove] (doc/qda/strategy.md). *)

(** Q(w) => @w f by logic, from what was proved or assumed before at w. *)
val by_logic : Ast.form -> Deriv.t option

(** After a proof [d] of Q(w) => @w f: f can be used from now on, and the
    derivation of => @eps f. [by_logic]: [d] is a proof by logic. *)
val accept : string -> Ast.form -> by_logic:bool -> Deriv.t -> Deriv.t option

(** f is assumed: from now on it can be used, without a proof. *)
val assume : string -> Ast.form -> unit
