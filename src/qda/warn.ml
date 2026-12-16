(* Warnings: a bug of a prover, an error of Z3, an unrolling that may not
   end. Each is printed on stderr as "warning: ..."; with --fatal-warnings,
   the first one stops the run ([abort], set by [Prove]: the report of a
   stopped run, exit status 3). *)

let fatal = ref false

(** Stop the run; [Prove] replaces it by the report of a stopped run. *)
let abort : (unit -> unit) ref = ref (fun () -> exit 3)

let report fmt =
  Printf.ksprintf
    (fun s ->
      Printf.eprintf "warning: %s\n%!" s;
      if !fatal then !abort ())
    fmt
