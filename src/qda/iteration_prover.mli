(** Assertions about iterations, those of a loop ([$*]p) or of nested calls
    ([(2 | 3)*]p): the tableau ([Cyclic_tableau]), with the program as its
    theory. The cycles are over the iterations, for invariants as for the
    induction axiom of PDL: a state gets closer. *)

(** Proves Q(w) => @w f ([Lemmas.general]), with the invariants proved before. *)
val prove : Ast.form -> Deriv.t option

(** f says something about iterations: it has a path with a star, but not only
    any* (all frames below). *)
val has_iterations : Ast.form -> bool
