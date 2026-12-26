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

(** The options of [cyclist qda prove], taken by [cyclist qda link] and
    [cyclist qda run] too. *)
type opts = {
  prove_recursive : bool;
  proofs : bool;
  stats_opt : bool;
  fatal_warnings : bool;
  quiet_opt : bool;
  silent : bool;
  proof_trace : bool;
  smt_dump : string option;
  proof_steps : int option;
  timeout : float option;
  rlimit : int option;
  unroll : int option;
  unroll_warn : int option;
  jobs : int option;
}

(** No option given. *)
val no_opts : opts

(** [opts_term ~hidden]: the options on the command line; with [hidden],
    not in the help (of a command that refers to that of [cyclist qda
    prove]). *)
val opts_term : hidden:bool -> opts Cmdliner.Term.t

(** [exits ~ok ~failure]: the exit statuses of a command of cyclist qda
    for its help: 0 [ok], 1 [failure], 2 an error, 130 and 143 a run
    stopped. *)
val exits : ok:string -> failure:string -> Cmdliner.Cmd.Exit.info list

(** The options given, as on a command line. *)
val args_of : opts -> string list

(** The options in effect for the proofs from now on (not --silent). *)
val setup : opts -> unit

(** What a proof cost: its time, steps and solver units, and the limits it
    hit. *)
type cost

(** The cost of a proof in its line; [true]: of one not proved (with the
    limits it hit). *)
val cost_text : cost -> bool -> string

(** [proves_from o hyps ~shown name f]: the formula [f] (named [name], a
    name not used before) proved from the formulas [hyps] alone, each
    assumed under its name (a name stands for one formula throughout), with
    the program in [Kernel.prog], as an assertion with the options [o]: the
    outcome, its cost, the names of the hypotheses the proof uses, and with
    --proofs its derivation under the name [shown]. *)
val proves_from :
  opts -> (string * Ast.form) list -> shown:string -> string -> Ast.form -> [ `Proved | `Failed | `Timed_out ] * cost * string list * string

(** [parallel_map jobs f l]: [f] on each item of [l], up to [jobs] at a time
    in processes of their own; the results in order, each printed after what
    it printed. *)
val parallel_map : int -> ('a -> 'b) -> 'a list -> 'b list

(** --stats: the statistics after the results. *)
val print_stats : unit -> unit

(** The time of a proof as reported: milliseconds, or seconds from 10 s
    on. *)
val took : float -> string

(** [status outcome subject what details] prints a status line
    "ok    subject: what (details)" (FAIL, trust: the other outcomes); only
    a FAIL line is printed with --quiet. *)
val status : [ `Ok | `Fail | `Trust ] -> string -> string -> string list -> unit

(** [proof_line ~notes name why]: the status line of the proof of a file
    read or linked: proof up to date (used checksum), or the reason and its
    note from [Parse.not_verified] (no proof, checksum missing; outdated
    proof, checksum wrong or trust version N, now M), with [notes] after
    them. *)
val proof_line : ?notes:string list -> string -> (string * string) option -> unit

(** --quiet: only the problems and the verdict are printed. *)
val quiet : bool ref

(** [say fmt ...] prints a line that reports no problem (not with
    [quiet]). *)
val say : ('a, out_channel, unit) format -> 'a

(** --silent: nothing is printed on stdout and stderr from now on. *)
val silence : unit -> unit

(** Names in a verdict: the first two, then "..." (all are listed above
    it). *)
val some_names : string list -> string

(** [verdict word parts] prints a line, then the verdict WORD (part | part
    ...), without the empty parts. *)
val verdict : string -> string list -> unit

(** [error msg] prints the error that ends a run (error: [msg]), then the
    verdict FAILURE (1 error). *)
val error : string -> unit
