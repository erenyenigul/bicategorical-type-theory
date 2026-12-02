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

(* Extension wires, then a π, at the head of a word. *)
let rec seam = function
  | g :: rest when is_ext g -> Option.map (List.cons g) (seam rest)
  | g :: _ when is_pi g -> Some [ g ]
  | _ -> None

(** Replace the wires [a, a + n) of the word above slice [k] by [repl], where
  they were produced: in a slice's codomain, or in the domain. Slices on the
  way that lie right of the wires shift by the change in width.
  [None] if the wires come from more than one place, or if [ok] rejects what
  follows them in the producer's output. *)
let rewrite_up ?(ok = fun _ -> true) (nf_red : nf_substitution_reduction) k a n repl :
    nf_substitution_reduction option =
  let delta = List.length repl - n in
  let rewrite (sub : nf_substitution) pos =
    if ok (List.drop (pos + n) sub.gens) then Some { sub with gens = splice sub.gens pos n repl }
    else None
  in
  (* slices above [k], bottom-up; [a] is the wires' position below the current slice *)
  let rec go a = function
    | [] -> Option.map (fun domain -> (domain, [])) (rewrite nf_red.domain a)
    | (slice : nf_substitution_reduction_slice) :: higher ->
      let ins, outs = substitution_reduction_arity slice.gen in
      if slice.offset + outs <= a then
        (* left of the wires: above it, they are [ins - outs] further *)
        Option.map (fun (domain, h) -> (domain, slice :: h)) (go (a + ins - outs) higher)
      else if slice.offset >= a + n then
        (* right of the wires: shifts *)
        Option.map (fun (domain, h) -> (domain, { slice with offset = slice.offset + delta } :: h)) (go a higher)
      else if slice.offset <= a && a + n <= slice.offset + outs then
        (* produced by this slice *)
        rewrite slice.gen.codomain (a - slice.offset)
        |> Option.map (fun codomain -> (nf_red.domain, { slice with gen = { slice.gen with codomain } } :: higher))
      else None
  in
  go a (List.rev (List.take k nf_red.slices))
  |> Option.map (fun (domain, higher) -> { domain; slices = List.rev higher @ List.drop k nf_red.slices })

(** Lift the wire at position [i] of the codomain of [nf_red] to [seam].
  A single wire always has one producer. *)
let fix_upper (nf_red : nf_substitution_reduction) (i : int) (seam : nf_substitution_gen list) :
    nf_substitution_reduction =
  Option.get (rewrite_up nf_red (List.length nf_red.slices) i 1 seam)

(** The mirror of [rewrite_up]: follow the wires [a, a + n) of the word above
  slice [k] down to the slice that consumes them, which then takes
  [List.length repl - n] more inputs. Slices on the way that lie right of the
  wires shift by that change. The wires themselves are replaced by the caller,
  where they are produced. [None] if they go to more than one place. *)
let rewrite_down (nf_red : nf_substitution_reduction) k a n repl :
    nf_substitution_reduction option =
  let delta = List.length repl - n in
  (* slices from [k] down; [a] is the wires' position above the current slice *)
  let rec go a = function
    | [] -> Some []  (* the wires reach the codomain *)
    | (slice : nf_substitution_reduction_slice) :: lower ->
      let ins, outs = substitution_reduction_arity slice.gen in
      if slice.offset + ins <= a then
        (* left of the wires: below it, they are [outs - ins] further *)
        Option.map (List.cons slice) (go (a + outs - ins) lower)
      else if slice.offset >= a + n then
        (* right of the wires: shifts *)
        Option.map (List.cons { slice with offset = slice.offset + delta }) (go a lower)
      else if slice.offset <= a && a + n <= slice.offset + ins then
        (* consumed by this slice *)
        Some ({ slice with gen = { slice.gen with inputs = slice.gen.inputs + delta } } :: lower)
      else None
  in
  go a (List.drop k nf_red.slices)
  |> Option.map (fun lower -> { nf_red with slices = List.take k nf_red.slices @ lower })

(** Lift the wire at position [j] of the domain of [nf_red] to [seam]: replace
  it in the domain, and let its consumer take the extra wires. A single wire
  always goes to one place. *)
let fix_lower (nf_red : nf_substitution_reduction) (j : int) (seam : nf_substitution_gen list) :
    nf_substitution_reduction =
  let lowered = Option.get (rewrite_down nf_red 0 j 1 seam) in
  { lowered with domain = { lowered.domain with gens = splice lowered.domain.gens j 1 seam } }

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
    compose nf_red1 (fix_lower nf_red2 i (Option.get (seam upper)))
  | Some (i, g :: _, (h :: _ as lower)) when is_pi g && is_ext h ->
    compose (fix_upper nf_red1 i (Option.get (seam lower))) nf_red2
  | Some _ ->
    raise_check_error (Unsupported "the two sides of a composition hide different terms in a seam; \
       equating them needs a reduction between them")

(* ------------------------------------------------------------------ *)
(* Absorption: Γ.r ▷ π ≡ 1 (extend-con-Red) *)

(** Remove every Γ.r node that can be absorbed: its input wires Γ.t come
  from one producer, and in that producer's output a seam follows them. The
  producer then outputs Γ.r's outputs Γ.t' instead, which does not change its
  boundary as a 1-cell, and the node is deleted. Removing one node can make
  another absorbable, so this repeats until none is left; it terminates
  because each step removes a slice. *)
let rec absorb (nf_red : nf_substitution_reduction) : nf_substitution_reduction =
  let absorb_slice k (slice : nf_substitution_reduction_slice) =
    match slice.gen.name with
    | RedExt _ when slice.gen.inputs > 0 -> (
      let followed_by_seam rest = Option.is_some (seam rest) in
      let inputs = slice.gen.inputs and outputs = slice.gen.codomain.gens in
      match rewrite_up ~ok:followed_by_seam nf_red k slice.offset inputs outputs with
      | Some absorbed -> Some { absorbed with slices = List.filteri (fun i _ -> i <> k) absorbed.slices }
      | None -> None)
    | _ -> None
  in
  (* stops at the first slice that can be absorbed *)
  match List.find_mapi absorb_slice nf_red.slices with
  | Some absorbed -> absorb absorbed
  | None -> nf_red

(* ------------------------------------------------------------------ *)
(* Normal form *)

(** Absorb, then put the slices in interchange normal form. Absorption only
  depends on which node produced which wires, not on the order of the
  slices, so it needs no interchange in between. Collapsing seams also
  belongs here. *)
let normalize (nf_red : nf_substitution_reduction) : nf_substitution_reduction =
  let nf_red = absorb nf_red in
  {
    nf_red with
    slices =
      Interchange.interchange_normal_form ~arity:substitution_reduction_arity
        ~source_width:(List.length nf_red.domain.gens) nf_red.slices;
  }
