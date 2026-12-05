(* 2-cells between contexts: diagrams of substitution reductions, normalized
   modulo comprehension (absorb, collapse, rename) and interchange. *)

open Data
open Errors
open Option_syntax
open Signature
open Substitution

(** Vertical composition. The first reduction's codomain and the second one's
  domain are equal as 1-cells, but not necessarily as words: one side may have
  the cancelled wire π_S where the other has the seam Ext g₁ … Ext gₙ · π_T.
  Both cancel to the same word (typing), so where they first differ, the side
  with an extension wire has the seam and the other side has the π it cancels
  to: that π is lifted to the seam (the other side forces the hidden term). *)
let compose (nf_red1 : nf_substitution_reduction) (nf_red2 : nf_substitution_reduction) :
    nf_substitution_reduction =
  let lift upper lower =
    let lifted =
      match upper, lower with
      | g :: _, h :: _ when is_ext g && is_pi h -> let+ s = seam upper in `Lower s
      | g :: _, h :: _ when is_pi g && is_ext h -> let+ s = seam lower in `Upper s
      | _ -> None
    in
    match lifted with
    | Some side -> side
    | None ->
      raise_check_error (Unsupported "the two sides of a composition hide different terms in a seam; \
         equating them needs a reduction between them")
  in
  Diagram.align lift nf_red1 nf_red2

(* ------------------------------------------------------------------ *)
(* Absorption: Γ.r ▷ π ≡ 1 (extend-con-Red) *)

(** Remove every Γ.r node that can be absorbed: its input wires Γ.t come
  from one producer, and in that producer's output a seam follows them. The
  producer then outputs Γ.r's outputs Γ.t' instead, which does not change its
  boundary as a 1-cell, and the node is deleted. Removing one node can make
  another absorbable, so this repeats until none is left; it terminates
  because each step removes a slice. *)
let absorb : nf_substitution_reduction -> nf_substitution_reduction =
  let step (nf_red : nf_substitution_reduction) =
    let absorb_slice k (slice : nf_substitution_reduction_slice) =
      match slice.label with
      | RedExt _ when slice.inputs > 0 -> (
        let followed_by_seam rest = Option.is_some (rest_of_seam rest) in
        let inputs = slice.inputs and outputs = slice.codomain.gens in
        let+ absorbed = Diagram.rewrite_up ~ok:followed_by_seam nf_red k slice.offset inputs outputs in
        { absorbed with slices = List.filteri (fun i _ -> i <> k) absorbed.slices })
      | _ -> None
    in
    (* the first slice that can be absorbed *)
    List.find_mapi absorb_slice nf_red.slices
  in
  Diagram.saturate step

(* ------------------------------------------------------------------ *)
(* Collapse: a seam that nothing reads part of becomes π_S *)

(* Where an extension wire is directly followed by a π: the innermost seams.
   A longer seam is a bundle only if its innermost seam is one too, so it
   collapses one pair at a time. *)
let rec seams ?(i = 0) = function
  | g :: (h :: _ as rest) when is_ext g && is_pi h -> i :: seams ~i:(i + 1) rest
  | _ :: rest -> seams ~i:(i + 1) rest
  | [] -> []

(** Collapse seams until none is left that can be. A seam can be collapsed
  when its wires travel together: from one producer (a slice, or the domain)
  to one consumer (a slice, or the codomain). Then no node reads part of it,
  so it is replaced by the wire π_S it cancels to, in the producer's output,
  and the consumer takes one wire instead of two. Terminates: each step
  removes a wire. *)
let collapse : nf_substitution_reduction -> nf_substitution_reduction =
  let step (nf_red : nf_substitution_reduction) =
    (* each producer's output word, the height below it, and its position there *)
    let producers =
      (0, 0, nf_red.domain.gens)
      :: List.mapi
           (fun p (slice : nf_substitution_reduction_slice) -> (p + 1, slice.offset, slice.codomain.gens))
           nf_red.slices
    in
    let collapse_seam (height, base, word) start =
      let cancelled = cancel_ext_pi (List.take 2 (List.drop start word)) in
      let a = base + start in
      (* the consumer must take both wires; then rewrite them at the producer *)
      let* lowered = Diagram.rewrite_down nf_red height a 2 cancelled in
      Diagram.rewrite_up lowered height a 2 cancelled
    in
    let collapse_in ((_, _, word) as producer) = List.find_map (collapse_seam producer) (seams word) in
    List.find_map collapse_in producers
  in
  Diagram.saturate step

(* ------------------------------------------------------------------ *)
(* Renaming hidden terms: Γ.ρ ▷ (Ext … π) ≡ 1 (extend-con-Red) *)

(* Position [i] of [word] is followed by Ext … Ext π. *)
let hidden word i = Option.is_some (rest_of_seam (List.drop i word))

(** Rename hidden term generators to their representatives. Renaming pushes
  a Γ.ρ along the wire, created and removed where the wire is hidden. So a
  wire is renamed when
  1. it is hidden in the word that stores its label (the domain or its
     producer's output), and
  2. a slice consumes it, or it reaches the codomain hidden.
  Otherwise the label is part of the boundary or of a declared node. *)
let rename (conn : connectivity) (nf_red : nf_substitution_reduction) : nf_substitution_reduction =
  (* nothing reads hidden terms unless a node has π in its boundary *)
  if not conn.pi_in_reduction_boundary then nf_red else
  let rename_gen (g : nf_substitution_gen) : nf_substitution_gen =
    match g.label with
    | TermExt ({ label = Gen t; _ } as tm_gen) ->
      (* a class shares one declared boundary, so [decl_*] stay correct *)
      { g with label = TermExt { tm_gen with label = Gen { t with name = representative conn t.name } } }
    | _ -> g
  in
  let codomain = (Diagram.codomain nf_red).gens in
  (* [word] is stored above slice [height], at position [base] of that level *)
  let rename_word height base word =
    let renamable i =
      hidden word i
      && match Diagram.reaches_codomain (List.drop height nf_red.slices) (base + i) with
         | None -> true
         | Some p -> hidden codomain p
    in
    List.mapi (fun i g -> if is_ext g && renamable i then rename_gen g else g) word
  in
  {
    domain = { nf_red.domain with gens = rename_word 0 0 nf_red.domain.gens };
    slices =
      List.mapi
        (fun k (slice : nf_substitution_reduction_slice) ->
          let codomain = slice.codomain in
          let gens = rename_word (k + 1) slice.offset codomain.gens in
          { slice with codomain = { codomain with gens }})
        nf_red.slices;
  }

(* ------------------------------------------------------------------ *)
(* Normal form *)

let normalize (conn: connectivity) (nf_red : nf_substitution_reduction) : nf_substitution_reduction =
  let nf_red = nf_red |> absorb |> collapse |> rename conn in
  Diagram.normalize_interchange nf_red
