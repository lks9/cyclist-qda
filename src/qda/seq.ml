(* Sequents Gamma => Delta of the calculus (Def. 6.3 of [1]), as a Cyclist sequent.

   Formulas are kept in the normal form of [Ast.norm_sf]: rigid formulas are
   distributed (Def. 6.4 of [1]) and written without a label, bound variables have
   canonical names. Gamma and Delta are sets, so exchange and contraction are
   implicit, as in [1].

   Thread values (Def. 6.8 of [1]) are the Cyclist tags of a sequent: a rigid term t
   with (0 <= t) in Gamma, or a membership atom (tau' in tau.alpha* ) in
   Gamma. Every thread value is interned once, so the same value has the same
   tag in every sequent.

   References [n] are those of src/qda/README.md. *)

open Generic
open Ast

module FS = Set.Make (struct
  type t = sf

  let compare = compare
end)

type t = { ante : FS.t; succ : FS.t }

let true_sf = Lab (eps, Tru)
let false_sf = Lab (eps, Fls)
let norm_set l = FS.of_list (List.map norm_sf l)

let mk ante succ =
  { ante = FS.remove true_sf (norm_set ante); succ = FS.remove false_sf (norm_set succ) }

let equal a b = FS.equal a.ante b.ante && FS.equal a.succ b.succ
let equal_upto_tags = equal
let compare_seq a b = match FS.compare a.ante b.ante with 0 -> FS.compare a.succ b.succ | c -> c
let ante s = FS.elements s.ante
let succ s = FS.elements s.succ
let in_ante s f = FS.mem (norm_sf f) s.ante
let in_succ s f = FS.mem (norm_sf f) s.succ
let add_ante fs s = { s with ante = FS.remove true_sf (FS.union s.ante (norm_set fs)) }
let add_succ fs s = { s with succ = FS.remove false_sf (FS.union s.succ (norm_set fs)) }
let rem_ante f s = { s with ante = FS.remove f s.ante }
let rem_succ f s = { s with succ = FS.remove f s.succ }
let subset a b = FS.subset a.ante b.ante && FS.subset a.succ b.succ
let size s = FS.cardinal s.ante + FS.cardinal s.succ
let hasQ s tau = FS.mem (mkQ tau) s.ante

(** The rigid formulas (without label) of a set. *)
let rigid set = FS.fold (fun f acc -> match f with Lab (_, g) when is_rigid_sf f -> g :: acc | _ -> acc) set []

let all_st s =
  FS.fold (fun f acc -> st_occ_sf f @ acc) (FS.union s.ante s.succ) [] |> List.sort_uniq compare

let state_vars s =
  FS.fold (fun f acc -> fst (fv_sf f) @ acc) (FS.union s.ante s.succ) [] |> List.sort_uniq compare

let logic_vars s =
  FS.fold (fun f acc -> snd (fv_sf f) @ acc) (FS.union s.ante s.succ) [] |> List.sort_uniq compare

let subst ?(st = []) ?(lv = []) s =
  mk (List.map (subst_sf ~st ~lv) (ante s)) (List.map (subst_sf ~st ~lv) (succ s))

(* ------------------------------------------------------------------------- *)
(* Thread values (Def. 6.8 of [1])                                          *)
(* ------------------------------------------------------------------------- *)

type tv = TTerm of term | TMem of st * st * rel

let thread_values s =
  FS.fold
    (fun f acc ->
      match f with
      | Lab ({ base = Eps; path = [] }, Cmp (Le, Num 0, t)) when rt t -> TTerm t :: acc
      | Mem (a, b, (RStar _ as r)) -> TMem (a, b, r) :: acc
      | _ -> acc)
    s.ante []

let tv_table : (tv, Tags.Elt.t) Hashtbl.t = Hashtbl.create 64

let tag_of tv =
  match Hashtbl.find_opt tv_table tv with
  | Some t -> t
  | None ->
      let t = Tags.mk ("v" ^ string_of_int (Hashtbl.length tv_table + 1)) in
      Hashtbl.replace tv_table tv t;
      t

let tags s = Tags.of_list (List.map tag_of (thread_values s))

(** A thread value after a substitution, in normal form. *)
let subst_tv ~st = function
  | TTerm t -> (
      match norm_sf (Lab (eps, Cmp (Le, Num 0, subst_term ~st t))) with
      | Lab (_, Cmp (Le, Num 0, t')) -> Some (TTerm t')
      | _ -> None)
  | TMem (a, b, r) -> Some (TMem (subst_st_st st [] a, subst_st_st st [] b, r))

(* ------------------------------------------------------------------------- *)
(* Printing                                                                  *)
(* ------------------------------------------------------------------------- *)

let to_string s =
  let side set = String.concat ", " (List.map string_of_sf (FS.elements set)) in
  side s.ante ^ " |- " ^ side s.succ

let pp fmt s = Format.pp_print_string fmt (to_string s)
