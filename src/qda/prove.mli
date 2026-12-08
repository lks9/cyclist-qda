(** The command [cyclist qda prove]: proves the assertions of an input file
    (see the README of this directory). *)

val cmd : unit Cmdliner.Cmd.t

(** The command [cyclist qda rules]: prints the derived rules (schemas)
    and their derivations. *)
val rules_cmd : unit Cmdliner.Cmd.t

(** The command line with the options of the input file of [cyclist qda
    prove] ([options ...;]) before those given: an option given on the
    command line wins. Other command lines are returned unchanged. *)
val with_file_options : string array -> string array
