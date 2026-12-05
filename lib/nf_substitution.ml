(* 1-cells between contexts: words of substitution generators. *)

open Nf

let is_ext (g : nf_substitution_gen) = match g.label with TermExt _ -> true | _ -> false
let is_pi (g : nf_substitution_gen) = match g.label with Pi -> true | _ -> false

(* extend-con-Tm: (Γ.g) π_T ≡ π_S, for g : S → T.
   Works on any word, raw or not. Read left to right with a stack: a Pi
   on top of an Ext removes the Ext and starts where it started (π_S),
   then may cancel the next Ext below. *)
let cancel_ext_pi (gens : nf_substitution_gen list) : nf_substitution_gen list =
  let rec push (stack : nf_substitution_gen list) (g : nf_substitution_gen) =
    match stack, g with
    | ({ label = TermExt _; _ } as ext) :: rest, { label = Pi; _ } ->
      push rest { g with domain = ext.domain }
    | _ -> g :: stack
  in
  List.rev (List.fold_left push [] gens)

(* Ext·π cancellation on a whole 1-cell: raw word → 1-cell normal form. *)
let cancel (s : nf_substitution) : nf_substitution =
  { s with gens = cancel_ext_pi s.gens }

(* Concatenation, then cancellation. *)
let compose (s1 : nf_substitution) (s2 : nf_substitution) : nf_substitution =
  cancel (concat_word s1 s2)

(* X[s][u] = X[u·s]. Composing with cancel also normalizes a raw [u]. *)
let subst_ty (ty : nf_ty) (u : nf_substitution) : nf_ty =
  match ty with
  | NfBaseTy (x, s) -> NfBaseTy (x, compose u s)

(* ------------------------------------------------------------------ *)
(* Seams: Ext g₁ … Ext gₙ · π_T, a word that cancels to π_S *)

(* The rest of a seam at the head of a word: extension wires, possibly
   none, then a π. *)
let rec rest_of_seam = function
  | g :: rest when is_ext g -> Option.map (List.cons g) (rest_of_seam rest)
  | g :: _ when is_pi g -> Some [ g ]
  | _ -> None

(* A seam at the head of a word: at least one extension wire, then a π. *)
let seam word =
  match rest_of_seam word with
  | Some (_ :: _ :: _ as s) -> Some s
  | _ -> None
