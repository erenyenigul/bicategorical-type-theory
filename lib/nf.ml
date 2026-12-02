(* Normal-form data types, their identities and arities. *)

type nf_context = nf_ty list

and nf_substitution_gen_name =
  | Gen of string
  | TermExt of nf_term_gen
  | Pi

and nf_substitution_gen = {
  name     : nf_substitution_gen_name;
  domain   : nf_context;
  codomain : nf_context;
}

and nf_substitution = {
  domain  : nf_context;
  codomain: nf_context;
  gens: nf_substitution_gen list
}

and nf_substitution_reduction_gen_name =
  | Gen of string
  | RedExt of nf_term_reduction_gen 

(* The node consumes the wires [offset, offset + inputs) of the word above
   it; those wires are the diagram's, so only their number is stored. *)
and nf_substitution_reduction_gen = {
  name: nf_substitution_reduction_gen_name;
  inputs  : int;
  codomain: nf_substitution;
}

(* One generator, [offset] wires from the left of the level above it. *)
and 'g slice = {
  offset: int;
  gen: 'g;
}

(* A 2-cell: source 1-cell and slices, top to bottom. *)
and ('c, 'g) reduction = {
  domain: 'c;
  slices: 'g slice list;
}

and nf_substitution_reduction_slice = nf_substitution_reduction_gen slice

and nf_substitution_reduction = (nf_substitution, nf_substitution_reduction_gen) reduction

(* algebraic variant type so that it can be extended later by type formers *)
and nf_ty = 
  | NfBaseTy of string * nf_substitution   (* X[s], s : Δ → Γ₀ normal; X declared in Γ₀ *)

and nf_term_gen_name =
  | Gen of string
  | RedMap of nf_ty * nf_substitution_reduction   (* map T α *)

and nf_term_gen = {
  name: nf_term_gen_name;
  context: nf_context;
  sub: nf_substitution;
  domain: nf_ty;
  codomain: nf_ty;
}

and nf_term = {
  context: nf_context;
  domain: nf_ty;
  codomain: nf_ty;
  gens: nf_term_gen list
}

and nf_term_reduction_gen = {
  name: string;
  sub : nf_substitution;
  domain: nf_term;
  codomain: nf_term;
}

and nf_term_reduction_slice = nf_term_reduction_gen slice

(* the context is [domain.context] *)
and nf_term_reduction = (nf_term, nf_term_reduction_gen) reduction


let codomain_nf_substitution_reduction (nf_red : nf_substitution_reduction) : nf_substitution =
  let step gens (s : nf_substitution_reduction_slice) =
    List.take s.offset gens @ s.gen.codomain.gens @ List.drop (s.offset + s.gen.inputs) gens
  in
  { nf_red.domain with gens = List.fold_left step nf_red.domain.gens nf_red.slices }

let substitution_reduction_arity (g : nf_substitution_reduction_gen) : int * int =
  (g.inputs, List.length g.codomain.gens)

let term_reduction_arity (g : nf_term_reduction_gen) : int * int =
  (List.length g.domain.gens, List.length g.codomain.gens)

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

and identity_term (nf_ctx: nf_context) (nf_ty: nf_ty) : nf_term = 
  {
    context = nf_ctx;
    domain = nf_ty;
    codomain = nf_ty;
    gens = [];
  }

and is_id_substitution (sub : nf_substitution) : bool =
  sub.gens = []

and is_id_term (term : nf_term) : bool =
  term.gens = []

and is_id_reduction (red : ('c, 'g) reduction) : bool =
  red.slices = []

and identity_term_reduction (nf_term: nf_term) : nf_term_reduction = 
  {
    domain = nf_term;
    slices = [];
  }
