(* Types over contexts. *)

open Data

(* The context the type lives in. *)
let context : nf_ty -> nf_context = function
  | NfBaseTy (_, s) -> s.domain

(* X[s][u] = X[u·s]. Composing with cancel also normalizes a raw [u]. *)
let subst (ty : nf_ty) (u : nf_substitution) : nf_ty =
  match ty with
  | NfBaseTy (x, s) -> NfBaseTy (x, Substitution.compose u s)
