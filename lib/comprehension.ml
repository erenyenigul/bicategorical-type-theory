open Nf
open Errors
open Option_syntax
open Signature

(** When we compose two substitution reductions, the first reduction's codomain
  and the second one's domain are equal as 1-cells, but not necessarily as words:
  one side may have the cancelled wire π_S where the other has the seam
  Ext g₁ … Ext gₙ · π_T. The side with π_S is lifted to the seam (the other side
  forces the hidden term), then the slices are concatenated. *)



let is_ext (g : nf_substitution_gen) = match g.name with TermExt _ -> true | _ -> false
let is_pi (g : nf_substitution_gen) = match g.name with Pi -> true | _ -> false


let splice l start len repl = List.take start l @ repl @ List.drop (start + len) l

(* The rest of a seam at the head of a word: extension wires, possibly
   none, then a π. *)
let rec rest_of_seam = function
  | g :: rest when is_ext g -> Option.map (List.cons g) (rest_of_seam rest)
  | g :: _ when is_pi g -> Some [ g ]
  | _ -> None

(* A seam at the head of a word: at least one extension wire, then a π. *)
let seam word =
  match rest_of_seam word with
  | Some (_ :: _ :: _ as s) -> Some s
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
    | [] ->
      let+ domain = rewrite nf_red.domain a in
      (domain, [])
    | (slice : nf_substitution_reduction_slice) :: higher ->
      let ins, outs = substitution_reduction_arity slice.gen in
      if slice.offset + outs <= a then
        (* left of the wires: above it, they are [ins - outs] further *)
        let+ domain, h = go (a + ins - outs) higher in
        (domain, slice :: h)
      else if slice.offset >= a + n then
        (* right of the wires: shifts *)
        let+ domain, h = go a higher in
        (domain, { slice with offset = slice.offset + delta } :: h)
      else if slice.offset <= a && a + n <= slice.offset + outs then
        (* produced by this slice *)
        let+ codomain = rewrite slice.gen.codomain (a - slice.offset) in
        (nf_red.domain, { slice with gen = { slice.gen with codomain } } :: higher)
      else None
  in
  let+ domain, higher = go a (List.rev (List.take k nf_red.slices)) in
  { domain; slices = List.rev higher @ List.drop k nf_red.slices }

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
        let+ lower = go (a + outs - ins) lower in
        slice :: lower
      else if slice.offset >= a + n then
        (* right of the wires: shifts *)
        let+ lower = go a lower in
        { slice with offset = slice.offset + delta } :: lower
      else if slice.offset <= a && a + n <= slice.offset + ins then
        (* consumed by this slice *)
        Some ({ slice with gen = { slice.gen with inputs = slice.gen.inputs + delta } } :: lower)
      else None
  in
  let+ lower = go a (List.drop k nf_red.slices) in
  { nf_red with slices = List.take k nf_red.slices @ lower }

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
      let followed_by_seam rest = Option.is_some (rest_of_seam rest) in
      let inputs = slice.gen.inputs and outputs = slice.gen.codomain.gens in
      let+ absorbed = rewrite_up ~ok:followed_by_seam nf_red k slice.offset inputs outputs in
      { absorbed with slices = List.filteri (fun i _ -> i <> k) absorbed.slices })
    | _ -> None
  in
  (* stops at the first slice that can be absorbed *)
  match List.find_mapi absorb_slice nf_red.slices with
  | Some absorbed -> absorb absorbed
  | None -> nf_red

(* ------------------------------------------------------------------ *)
(* Normal form *)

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
let rec collapse (nf_red : nf_substitution_reduction) : nf_substitution_reduction =
  (* each producer's output word, the height below it, and its position there *)
  let producers =
    (0, 0, nf_red.domain.gens)
    :: List.mapi
         (fun p (slice : nf_substitution_reduction_slice) -> (p + 1, slice.offset, slice.gen.codomain.gens))
         nf_red.slices
  in
  let collapse_seam (height, base, word) start =
    let cancelled = Subst.cancel_ext_pi (List.take 2 (List.drop start word)) in
    let a = base + start in
    (* the consumer must take both wires; then rewrite them at the producer *)
    let* lowered = rewrite_down nf_red height a 2 cancelled in
    rewrite_up lowered height a 2 cancelled
  in
  let collapse_in ((_, _, word) as producer) = List.find_map (collapse_seam producer) (seams word) in
  match List.find_map collapse_in producers with
  | Some collapsed -> collapse collapsed
  | None -> nf_red

(* ------------------------------------------------------------------ *)
(* Renaming hidden terms: Γ.ρ ▷ (Ext … π) ≡ 1 (extend-con-Red) *)

(* Position [i] of [word] is followed by Ext … Ext π. *)
let hidden word i = Option.is_some (rest_of_seam (List.drop i word))

(* Where the wire at position [a] above [slices] ends: [Some p] at position
   [p] of the codomain, [None] in a slice. *)
let rec reaches_codomain a = function
  | [] -> Some a
  | (slice : nf_substitution_reduction_slice) :: lower ->
    let ins, outs = substitution_reduction_arity slice.gen in
    if slice.offset + ins <= a then reaches_codomain (a + outs - ins) lower  (* left of the wire *)
    else if slice.offset > a then reaches_codomain a lower                  (* right of the wire *)
    else None                                                               (* consumed *)

(** Rename hidden term generators to their representatives. Renaming pushes
  a Γ.ρ along the wire, created and removed where the wire is hidden. So a
  wire is renamed when
  1. it is hidden in the word that stores its label (the domain or its
     producer's output), and
  2. a slice consumes it, or it reaches the codomain hidden.
  Otherwise the label is part of the boundary or of a declared node. *)
let rename (sgn : checked_signature) (nf_red : nf_substitution_reduction) : nf_substitution_reduction =
  (* nothing reads hidden terms unless a node has π in its boundary *)
  if not sgn.connectivity.pi_in_reduction_boundary then nf_red else
  let rename_gen (g : nf_substitution_gen) : nf_substitution_gen =
    match g.name with
    | TermExt ({ name = Gen name; _ } as tm_gen) ->
      { g with name = TermExt { tm_gen with name = Gen (representative sgn name) } }
    | _ -> g
  in
  let codomain = (codomain_nf_substitution_reduction nf_red).gens in
  (* [word] is stored above slice [height], at position [base] of that level *)
  let rename_word height base word =
    let renamable i =
      hidden word i
      && match reaches_codomain (base + i) (List.drop height nf_red.slices) with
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
          let codomain = slice.gen.codomain in
          let gens = rename_word (k + 1) slice.offset codomain.gens in
          { slice with gen = { slice.gen with codomain = { codomain with gens } } })
        nf_red.slices;
  }

let normalize (sgn: checked_signature) (nf_red : nf_substitution_reduction) : nf_substitution_reduction =
  let nf_red = nf_red |> absorb |> collapse |> rename sgn in
  {
    nf_red with
    slices =
      Interchange.interchange_normal_form ~arity:substitution_reduction_arity
        ~source_width:(List.length nf_red.domain.gens) nf_red.slices;
  }
