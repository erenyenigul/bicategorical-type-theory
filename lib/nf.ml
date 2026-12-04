(* Normal-form data types, their identities and arities. *)

type ('obj, 'gen_label) nf_gen = {
  domain: 'obj;
  codomain: 'obj;
  label: 'gen_label;
}

type ('obj, 'gen_label) nf_word = {
  domain: 'obj;
  codomain: 'obj;
  gens: ('obj, 'gen_label) nf_gen list;
}

(* One generator, [offset] wires from the left of the level above it. *)
and ('obj, 'gen_label, 'slice_label) slice = {
  label: 'slice_label;
  offset: int;
  inputs: int;
  codomain: ('obj, 'gen_label) nf_word;
}

(* A 2-cell: source 1-cell and slices, top to bottom. *)
and ('obj, 'gen_label, 'slice_label) reduction = {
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

and nf_term_gen_label =
  | Gen of string * nf_substitution
  | RedMap of nf_ty * nf_substitution_reduction   (* map T α *)

and nf_term_gen = (nf_ty, nf_term_gen_label) nf_gen
and nf_term = (nf_ty, nf_term_gen_label) nf_word

and nf_term_reduction_slice_label = {
  name: string;
  sub : nf_substitution;
}

(* the context is [domain.context] *)
and nf_term_reduction = (nf_ty, nf_term_gen_label, nf_term_reduction_slice_label) reduction
and nf_term_reduction_slice = (nf_ty, nf_term_gen_label, nf_term_reduction_slice_label) slice

let codomain_nf_substitution_reduction (nf_red : nf_substitution_reduction) : nf_substitution =
  let step gens s =
    List.take s.offset gens @ s.codomain.gens @ List.drop (s.offset + s.inputs) gens
  in
  { nf_red.domain with gens = List.fold_left step nf_red.domain.gens nf_red.slices }

let arity (s : ('obj, 'b, 'slice_label) slice) : int * int =
  (s.inputs, List.length s.codomain.gens)

let rec identity_substitution (nf_ctx: nf_context) : nf_substitution =
  {
    domain = nf_ctx;
    codomain = nf_ctx;
    gens = [];
  }

and identity_substitution_reduction (nf_sub: nf_substitution) : nf_substitution_reduction = 
  {
    domain = nf_sub;
    slices = [];
  }

and identity_term (nf_ty: nf_ty) : nf_term = 
  {
    domain = nf_ty;
    codomain = nf_ty;
    gens = [];
  }

and is_id_substitution (sub : nf_substitution) : bool =
  sub.gens = []

and is_id_term (term : nf_term) : bool =
  term.gens = []

and is_id_reduction (red : ('obj, 'gen_label, 'slice_label) reduction) : bool =
  red.slices = []

and identity_term_reduction (nf_term: nf_term) : nf_term_reduction = 
  {
    domain = nf_term;
    slices = [];
  }

let context_of_ty : nf_ty -> nf_context = function
  | NfBaseTy (_, s) -> s.domain

let context_of_term : nf_term -> nf_context = fun term -> context_of_ty term.domain