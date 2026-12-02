open Nf
open Errors

(** When we compose two substitution reductions, the first reduction's codomain
  and the second one's domain are equal as 1-cells, but not necessarily as words:
  one side may have the cancelled wire π_S where the other has the seam
  Ext g₁ … Ext gₙ · π_T. The side with π_S is lifted to the seam (the other side
  forces the hidden term), then the slices are concatenated. *)

let is_ext (g : nf_substitution_gen) = match g.name with TermExt _ -> true | _ -> false
let is_pi (g : nf_substitution_gen) = match g.name with Pi -> true | _ -> false


let splice l start len repl = List.take start l @ repl @ List.drop (start + len) l

(* The seam at the head of a word: extension wires, up to and including the first π. *)
let rec seam = function
  | g :: rest when is_ext g -> g :: seam rest
  | g :: _ -> [ g ]
  | [] -> []

(** Lift the wire at position [i] of the codomain of [nf_red] to [seam].
  Follow the wire up to the node that produced it (or to the domain) and
  replace it there. Nodes below that producer and right of the wire shift by
  the change in width. *)
let fix_upper (nf_red : nf_substitution_reduction) (i : int) (seam : nf_substitution_gen list) :
    nf_substitution_reduction =
  let delta = List.length seam - 1 in
  (* slices bottom-up; [i] is the wire's position below the current slice *)
  let rec go i = function
    | [] -> (Some i, [])  (* reached the top: the wire comes from the domain *)
    | (slice : nf_substitution_reduction_slice) :: above ->
      let ins, outs = substitution_reduction_arity slice.gen in
      if slice.offset + outs <= i then
        (* left of the wire: above it, the wire is [ins - outs] further *)
        let found, above = go (i + ins - outs) above in
        (found, slice :: above)
      else if slice.offset > i then
        (* right of the wire: shifts *)
        let found, above = go i above in
        (found, { slice with offset = slice.offset + delta } :: above)
      else
        (* produced by this slice *)
        let cod = slice.gen.codomain in
        let gens = splice cod.gens (i - slice.offset) 1 seam in
        (None, { slice with gen = { slice.gen with codomain = { cod with gens } } } :: above)
  in
  let found, slices_rev = go i (List.rev nf_red.slices) in
  let domain =
    match found with
    | Some j -> { nf_red.domain with gens = splice nf_red.domain.gens j 1 seam }
    | None -> nf_red.domain
  in
  { domain; slices = List.rev slices_rev }

(** Lift the wire at position [j] of the domain of [nf_red] to [seam].
  Replace it in the domain, then follow it down to the node that consumes it,
  which now takes [delta] more inputs. Nodes above that consumer and right of
  the wire shift by the change in width. *)
let fix_lower (nf_red : nf_substitution_reduction) (j : int) (seam : nf_substitution_gen list) :
    nf_substitution_reduction =
  let delta = List.length seam - 1 in
  (* slices top-down; [j] is the wire's position above the current slice *)
  let rec go j = function
    | [] -> []  (* reaches the codomain untouched *)
    | (slice : nf_substitution_reduction_slice) :: below ->
      let ins, outs = substitution_reduction_arity slice.gen in
      if slice.offset + ins <= j then
        (* left of the wire: below it, the wire is [outs - ins] further *)
        slice :: go (j + outs - ins) below
      else if slice.offset > j then
        (* right of the wire: shifts *)
        { slice with offset = slice.offset + delta } :: go j below
      else
        (* consumed by this slice *)
        { slice with gen = { slice.gen with inputs = slice.gen.inputs + delta } } :: below
  in
  {
    domain = { nf_red.domain with gens = splice nf_red.domain.gens j 1 seam };
    slices = go j nf_red.slices;
  }

(* Both words cancel to the same word (typing). So where they first differ,
   the side with an extension wire has the seam and the other side has the π
   it cancels to: that π is lifted to the seam. *)
let rec compose (nf_red1 : nf_substitution_reduction) (nf_red2 : nf_substitution_reduction) :
    nf_substitution_reduction =
    let codomain = codomain_nf_substitution_reduction nf_red1 in
    let domain = nf_red2.domain in
  
    let rec first_mismatch i = function
    | g1 :: upper, g2 :: lower when g1 = g2 -> first_mismatch (i + 1) (upper, lower)
    | [], [] -> None
    | upper, lower -> Some (i, upper, lower)
  in
  match first_mismatch 0 (codomain.gens, domain.gens) with
  | None -> { domain = nf_red1.domain; slices = nf_red1.slices @ nf_red2.slices }
  | Some (i, (g :: _ as upper), h :: _) when is_ext g && is_pi h ->
    compose nf_red1 (fix_lower nf_red2 i (seam upper))
  | Some (i, g :: _, (h :: _ as lower)) when is_pi g && is_ext h ->
    compose (fix_upper nf_red1 i (seam lower)) nf_red2
  | Some _ ->
    raise_check_error (Unsupported "the two sides of a composition hide different terms in a seam; \
       equating them needs a reduction between them")

(** Interchange only, for now. Absorption (Γ.r ▷ π ≡ 1) and collapsing
  seams belong here too. *)
let normalize (nf_red : nf_substitution_reduction) : nf_substitution_reduction =
  {
    nf_red with
    slices =
      Interchange.interchange_normal_form ~arity:substitution_reduction_arity
        ~source_width:(List.length nf_red.domain.gens) nf_red.slices;
  }
