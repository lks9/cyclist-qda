(** The command [cyclist qda prove]: proves the assertions of an input file
    (see the README of this directory). *)

val cmd : unit Cmdliner.Cmd.t

(** The command [cyclist qda rules]: prints the derived rules (schemas)
    and their derivations. *)
val rules_cmd : unit Cmdliner.Cmd.t
