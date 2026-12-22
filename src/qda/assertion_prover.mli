(** Proves the assertions of a file. Each is proved by the first of these that
    succeeds (doc/qda/strategy.md): by logic from the assertions before it
    ([Cyclic_tableau] without the program); as a contract of a loop or recursion ([Contract_prover]); then, if
    it is about iterations, by [Iteration_prover], or else as one question to
    [Symex_prover] ([Basic_assertions]). *)

type outcome = Proved of Deriv.t | Failed | Timed_out of string list  (** where it was stopped *)

(** What an assertion cost: its time, steps and solver units, and the limits it
    hit (option, times). *)
type cost = { time : float; steps : int; rlimit : int; hit : (string * int) list }

(** The file is read from top to bottom: each assertion uses the assumptions
    and assertions before it that it names (by their statement, also one not
    proved). [report] gets each with its outcome (the
    derivation for the root, if proved). [steps], [timeout]: the budget of an
    assertion (--steps, --timeout), [Smt.step] and seconds. *)
val run : ?steps:int -> ?timeout:float -> Parse.goal list -> report:(Parse.goal -> outcome -> cost -> unit) -> unit

(** Where the proof is now, for the report of one that is stopped: the most
    frames that symbolic execution entered again per procedure, the limits hit,
    and the goal it was at. *)
val progress : unit -> string list
