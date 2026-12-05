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

(* [Gen] is a declared Γ ⊢ t : S → T under [sub] : Δ → Γ. It carries S and T,
   so rewriting (rew-tm) needs no signature lookup. They are determined by
   [name], so they do not change equality. *)
and nf_term_gen_label =
  | Gen of { name: string; sub: nf_substitution; decl_domain: nf_ty; decl_codomain: nf_ty }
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

let codomain_of_reduction (nf_red : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label) nf_word =
  let step gens s =
    List.take s.offset gens @ s.codomain.gens @ List.drop (s.offset + s.inputs) gens
  in
  { nf_red.domain with gens = List.fold_left step nf_red.domain.gens nf_red.slices }

let arity_of_slice (s : ('obj, 'b, 'slice_label) slice) : int * int =
  (s.inputs, List.length s.codomain.gens)

let rec identity_word (obj: 'obj) : ('obj, 'gen_label) nf_word =
  {
    domain = obj;
    codomain = obj;
    gens = [];
  }

and identity_reduction (nf_word: ('obj, 'gen_label) nf_word) : ('obj, 'gen_label, 'slice_label) reduction = 
  {
    domain = nf_word;
    slices = [];
  }

and is_id_word (word : ('obj, 'gen_label) nf_word) : bool =
  word.gens = []

and is_id_reduction (red : ('obj, 'gen_label, 'slice_label) reduction) : bool =
  red.slices = []

let context_of_ty : nf_ty -> nf_context = function
  | NfBaseTy (_, s) -> s.domain

let context_of_term : nf_term -> nf_context = fun term -> context_of_ty term.domain

let rec saturate_reduction (f: ('obj, 'gen_label, 'slice_label) reduction -> ('obj, 'gen_label, 'slice_label) reduction option) (red : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  match f red with
  | Some red' -> saturate_reduction f red'
  | None -> red

let concat_word (word1: ('obj, 'gen_label) nf_word) (word2: ('obj, 'gen_label) nf_word) : ('obj, 'gen_label) nf_word =
  let gens = word1.gens @ word2.gens in
  { 
    domain = word1.domain; 
    codomain = word2.codomain; 
    gens 
  } 

let concat_reduction (red1: ('obj, 'gen_label, 'slice_label) reduction) (red2: ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  let gens = red1.slices @ red2.slices in
  { 
    domain = red1.domain; 
    slices = gens 
  }

let lwhisker_reduction (nf_word: ('obj, 'gen_label) nf_word) (nf_red: ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  let shift = List.length nf_word.gens in
  { domain = concat_word nf_word nf_red.domain;
    slices = List.map (fun (slice: ('obj, 'gen_label, 'slice_label) slice) ->
      { slice with offset = slice.offset + shift }) nf_red.slices }

let rwhisker_reduction (nf_red: ('obj, 'gen_label, 'slice_label) reduction) (nf_word: ('obj, 'gen_label) nf_word) : ('obj, 'gen_label, 'slice_label) reduction =
  {
    domain = concat_word nf_red.domain nf_word;
    slices = nf_red.slices;
  }