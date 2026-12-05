(* The normal-form datatypes: the generic words and diagrams of [Diagram],
   instantiated with the generators of the type theory. *)

type ('obj, 'gen_label) nf_gen = ('obj, 'gen_label) Diagram.nf_gen = {
  domain: 'obj;
  codomain: 'obj;
  label: 'gen_label;
}

type ('obj, 'gen_label) nf_word = ('obj, 'gen_label) Diagram.nf_word = {
  domain: 'obj;
  codomain: 'obj;
  gens: ('obj, 'gen_label) nf_gen list;
}

and ('obj, 'gen_label, 'slice_label) slice = ('obj, 'gen_label, 'slice_label) Diagram.slice = {
  label: 'slice_label;
  offset: int;
  inputs: int;
  codomain: ('obj, 'gen_label) nf_word;
}

and ('obj, 'gen_label, 'slice_label) reduction = ('obj, 'gen_label, 'slice_label) Diagram.reduction = {
  domain: ('obj, 'gen_label) nf_word;
  slices: ('obj, 'gen_label, 'slice_label) slice list;
}

type nf_context = nf_ty list

and nf_substitution_gen_label =
  | Gen of string
  | TermExt of nf_term_gen
  | Pi

and nf_substitution_gen = (nf_context, nf_substitution_gen_label) nf_gen
and nf_substitution = (nf_context, nf_substitution_gen_label) nf_word

and nf_substitution_reduction_slice_label = 
  | Gen of string
  | RedExt of nf_term_reduction_slice_label

and nf_substitution_reduction = (nf_context, nf_substitution_gen_label, nf_substitution_reduction_slice_label) reduction
and nf_substitution_reduction_slice = (nf_context, nf_substitution_gen_label, nf_substitution_reduction_slice_label) slice

(* algebraic variant type so that it can be extended later by type formers *)
and nf_ty = 
  | NfBaseTy of string * nf_substitution   (* X[s], s : Δ → Γ₀ normal; X declared in Γ₀ *)

(* [Gen] is a declared Γ ⊢ t : S → T under [sub] : Δ → Γ. It carries S and T,
   so rewriting (rew-tm) needs no signature lookup. They are determined by
   [name], so they do not change equality. *)
and nf_term_gen_label =
  | Gen of { name: string; sub: nf_substitution; decl_domain: nf_ty; decl_codomain: nf_ty }
  | RedMap of nf_ty * nf_substitution_reduction   (* map T α *)

and nf_term_gen = (nf_ty, nf_term_gen_label) nf_gen
and nf_term = (nf_ty, nf_term_gen_label) nf_word

(* A declared Γ | S ⊢ τ : t ⇝ t' under [sub] : Δ → Γ. It carries t' as
   declared, so rew-red can substitute it again. Determined by [name], so it
   does not change equality. *)
and nf_term_reduction_slice_label = {
  name: string;
  sub : nf_substitution;
  decl_codomain : nf_term;
}

(* the context is [domain.context] *)
and nf_term_reduction = (nf_ty, nf_term_gen_label, nf_term_reduction_slice_label) reduction
and nf_term_reduction_slice = (nf_ty, nf_term_gen_label, nf_term_reduction_slice_label) slice
