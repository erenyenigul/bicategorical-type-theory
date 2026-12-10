(* Normal forms → syntax: the inverse direction of [Normalize]. For a
   checked x, [Normalize] of the readback of [Normalize x] is [Normalize x]
   again, so equal things read back the same. Used to print boundaries. *)

open Syntax
open Nf.Data

let is_id = Nf.Diagram.is_id_word

(* nf contexts list the last type first. *)
let rec context (c : nf_context) : context = List.fold_right (fun t g -> Extend (ty t, g)) c Nil

and ty (NfBaseTy (x, s) : nf_ty) : ty = if is_id s then BaseTy x else SubTy (BaseTy x, substitution s)

(* A word: its generators composed left to right, or the identity. *)
and substitution (w : nf_substitution) : substitution =
  match List.map substitution_gen w.gens with
  | [] -> Id (context w.domain)
  | g :: gs -> List.fold_left (fun a b : substitution -> Compose (a, b)) g gs

and substitution_gen (g : nf_substitution_gen) : substitution =
  match g.label, g.domain with
  | Gen x, _ -> Var x
  | TermExt t, _ -> ExtendConTm (term_gen t)
  | Pi, t :: g' -> Weaken (context g', ty t)
  | Pi, [] -> invalid_arg "Readback: π out of an empty context"

and term (w : nf_term) : term =
  match List.map term_gen w.gens with
  | [] -> Id (context (Nf.Ty.context w.domain), ty w.domain)
  | g :: gs -> List.fold_left (fun a b : term -> Compose (a, b)) g gs

and term_gen (g : nf_term_gen) : term =
  match g.label with
  | Gen { name; sub; _ } -> if is_id sub then Var name else SubTm (Var name, substitution sub)
  | RedMap (t, red) -> Map (ty t, substitution_reduction red)

(* A diagram, slice by slice: each slice is its node whiskered by the wires
   left and right of it, and the slices compose vertically. *)
and substitution_reduction (d : nf_substitution_reduction) : substitution_reduction =
  let word gens : substitution = substitution { d.domain with gens } in
  let node (s : nf_substitution_reduction_slice) : substitution_reduction =
    match s.label with
    | Gen x -> Var x
    | RedExt l -> ExtendConRed (term_reduction_node l)
  in
  let slice gens (s : nf_substitution_reduction_slice) : substitution_reduction =
    let left = List.take s.offset gens and right = List.drop (s.offset + s.inputs) gens in
    let r = if right = [] then node s else RightWhisker (node s, word right) in
    if left = [] then r else LeftWhisker (word left, r)
  in
  let rec go gens = function
    | [] -> []
    | (s : nf_substitution_reduction_slice) :: lower ->
      slice gens s :: go (List.take s.offset gens @ s.codomain.gens @ List.drop (s.offset + s.inputs) gens) lower
  in
  match go d.domain.gens d.slices with
  | [] -> Id (substitution d.domain)
  | r :: rs -> List.fold_left (fun a b : substitution_reduction -> Compose (a, b)) r rs

and term_reduction_node ({ name; sub; _ } : nf_term_reduction_slice_label) : term_reduction =
  if is_id sub then Var name else SubRed (Var name, substitution sub)

let term_reduction (d : nf_term_reduction) : term_reduction =
  let word gens : term = term { d.domain with gens } in
  let slice gens (s : nf_term_reduction_slice) : term_reduction =
    let left = List.take s.offset gens and right = List.drop (s.offset + s.inputs) gens in
    let n = term_reduction_node s.label in
    let r = if right = [] then n else RightWhisker (n, word right) in
    if left = [] then r else LeftWhisker (word left, r)
  in
  let rec go gens = function
    | [] -> []
    | (s : nf_term_reduction_slice) :: lower ->
      slice gens s :: go (List.take s.offset gens @ s.codomain.gens @ List.drop (s.offset + s.inputs) gens) lower
  in
  match go d.domain.gens d.slices with
  | [] -> Id (term d.domain)
  | r :: rs -> List.fold_left (fun a b : term_reduction -> Compose (a, b)) r rs
