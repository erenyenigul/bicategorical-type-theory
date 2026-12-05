(* 2-cells between terms: diagrams of term reductions. *)

open Data
open Signature

(* ------------------------------------------------------------------ *)
(* Substitution *)

let subst_slice (conn : connectivity) (slice : nf_term_reduction_slice) (sub : nf_substitution) :
    nf_term_reduction_slice =
  (* offsets unchanged: each generator maps to one generator *)
  if Diagram.is_id_word sub then slice
  else
    { slice with
      label = { slice.label with sub = Substitution.compose sub slice.label.sub };
      codomain = Term.subst conn slice.codomain sub }

let subst (conn : connectivity) (red : nf_term_reduction) (sub : nf_substitution) : nf_term_reduction =
  if Diagram.is_id_word sub then red
  else
    { domain = Term.subst conn red.domain sub;
      slices = List.map (fun s -> subst_slice conn s sub) red.slices }

(* ------------------------------------------------------------------ *)
(* Γ.r : Γ.t ⇝ Γ.t', a substitution reduction *)

let extend_con (red : nf_term_reduction) : nf_substitution_reduction =
  {
    domain = Term.extend_con red.domain;
    slices = List.map (fun (slice : nf_term_reduction_slice) : nf_substitution_reduction_slice ->
      { offset = slice.offset;
        label = RedExt slice.label;
        (* one extension wire per term generator *)
        inputs = slice.inputs;
        codomain = Term.extend_con slice.codomain }) red.slices;
  }

(* ------------------------------------------------------------------ *)
(* Normal form *)

(** rew-red on a term reduction diagram, until it no longer applies:
    τ[s] ▷ map T ρ  ≡  map S ρ ◁ τ[s']     (Γ ⊢ τ : t ⇝ t', ρ : s ⇝ s' : Δ → Γ)
  A map wire of the domain that no node touches passes the block to its
  left: the wire t[s] right before it, and every node below that only takes
  wires coming from it. The map then becomes map S ρ (rew-tm on the wire),
  and the block's nodes go from s to s' and shift right by one. *)
let slide_maps (_conn : connectivity) (_d : nf_term_reduction) : nf_term_reduction =
  failwith "lol"

let normalize (conn : connectivity) (d : nf_term_reduction) : nf_term_reduction =
  Diagram.normalize_interchange (slide_maps conn d)
