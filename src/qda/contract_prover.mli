(** Contracts of loops and recursive procedures, also of those with a body
    specification: the tableau ([Cyclic_tableau]), with the program as its
    theory. The cycles are over the calls (a repeat is one): a value gets
    smaller. It goes back to the recursion scheme of Sect. 8.2 of [1]. *)

(** The calls that unknown code can make, by the body specifications of the
    file ([Plan.rely_edges]); set once for a file, as [Kernel.prog]. *)
val edges : (int * int) list ref

(** Proves Q(w) => @w f ([Lemmas.general]) for an assertion f with this name,
    if f is such a contract, several of them, or one for the calls of a
    procedure in another one. *)
val prove : string -> Ast.form -> Deriv.t option

(** The contracts that f joins, by /\ or with the same consequent for several
    procedures, if there are several. *)
val joined : Ast.form -> Ast.form list
