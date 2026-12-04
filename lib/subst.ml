(* Operations on 1-cells between contexts: words of substitution generators. *)

open Nf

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
let rewrite_nf_substitution (s : nf_substitution) : nf_substitution =
  { s with gens = cancel_ext_pi s.gens }

(* Composes two reductions, and then applies cancellation rule to make it in normal form. *)
let compose_nf_substitution (nf_sub1: nf_substitution) (nf_sub2: nf_substitution) : nf_substitution =
  let gens = nf_sub1.gens @ nf_sub2.gens in
    rewrite_nf_substitution {
      domain = nf_sub1.domain;
      codomain = nf_sub2.codomain;
      gens
    }

(* Only concats the generator lists without applying cancellation. It is not in normal form. Useful for diagram_of_substitution_reduction function *)
let concat_nf_substitution (nf_sub1: nf_substitution) (nf_sub2: nf_substitution) : nf_substitution =
  let gens = nf_sub1.gens @ nf_sub2.gens in
  {
    domain = nf_sub1.domain;
    codomain = nf_sub2.codomain;
    gens = gens
  }

(* X[s][u] = X[u·s]. Composing with cancel also normalizes a raw [u]. *)
let subst_nf_ty (ty: nf_ty) (u: nf_substitution) : nf_ty =
  match ty with
  | NfBaseTy (x, s) -> NfBaseTy (x, compose_nf_substitution u s)
