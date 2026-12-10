(* String diagrams, generic in their objects and labels: words of
   generators (1-cells) and diagrams of slices (2-cells), their operations,
   and normalization modulo interchange. Nothing here is specific to the
   type theory. *)

open Option_syntax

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

(* [word] with its generators [start, start + len) replaced by [repl]. The
   word's boundary is kept: [repl] must have the same as what it replaces. *)
let splice_word (word : ('obj, 'gen_label) nf_word) (start : int) (len : int)
    (repl : ('obj, 'gen_label) nf_gen list) : ('obj, 'gen_label) nf_word =
  { word with gens = List.take start word.gens @ repl @ List.drop (start + len) word.gens }

let codomain (nf_red : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label) nf_word =
  let step word s = splice_word word s.offset s.inputs s.codomain.gens in
  List.fold_left step nf_red.domain nf_red.slices

let arity (s : ('obj, 'b, 'slice_label) slice) : int * int =
  (s.inputs, List.length s.codomain.gens)

let rec identity_word (obj: 'obj) : ('obj, 'gen_label) nf_word =
  {
    domain = obj;
    codomain = obj;
    gens = [];
  }

and identity (nf_word: ('obj, 'gen_label) nf_word) : ('obj, 'gen_label, 'slice_label) reduction = 
  {
    domain = nf_word;
    slices = [];
  }

and is_id_word (word : ('obj, 'gen_label) nf_word) : bool =
  word.gens = []

and is_id (red : ('obj, 'gen_label, 'slice_label) reduction) : bool =
  red.slices = []

let rec saturate (f : 'a -> 'a option) (x : 'a) : 'a =
  match f x with
  | Some x' -> saturate f x'
  | None -> x

let concat_word (word1: ('obj, 'gen_label) nf_word) (word2: ('obj, 'gen_label) nf_word) : ('obj, 'gen_label) nf_word =
  let gens = word1.gens @ word2.gens in
  { 
    domain = word1.domain; 
    codomain = word2.codomain; 
    gens 
  } 

let concat (red1: ('obj, 'gen_label, 'slice_label) reduction) (red2: ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  let gens = red1.slices @ red2.slices in
  { 
    domain = red1.domain; 
    slices = gens 
  }

(* The slice moved [n] wires to the right (left if [n] is negative). *)
let shift (n : int) (slice : ('obj, 'gen_label, 'slice_label) slice) : ('obj, 'gen_label, 'slice_label) slice =
  { slice with offset = slice.offset + n }

let lwhisker (nf_word: ('obj, 'gen_label) nf_word) (nf_red: ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  { domain = concat_word nf_word nf_red.domain;
    slices = List.map (shift (List.length nf_word.gens)) nf_red.slices }

let rwhisker (nf_red: ('obj, 'gen_label, 'slice_label) reduction) (nf_word: ('obj, 'gen_label) nf_word) : ('obj, 'gen_label, 'slice_label) reduction =
  {
    domain = concat_word nf_red.domain nf_word;
    slices = nf_red.slices;
  }

(* ------------------------------------------------------------------ *)
(* Following wires down                                                *)
(*                                                                     *)
(* A slice at [offset] takes the wires [offset, offset + inputs). One   *)
(* with no inputs sits right before the wire at [offset].              *)
(* ------------------------------------------------------------------ *)

(* Where the wire at position [a] above [slices] ends: [Some p] at position
   [p] of the codomain, [None] in a slice. *)
let rec reaches_codomain (slices : ('obj, 'gen_label, 'slice_label) slice list) (a : int) : int option =
  match slices with
  | [] -> Some a
  | slice :: lower ->
    let ins, outs = arity slice in
    if slice.offset + ins <= a then reaches_codomain lower (a + outs - ins)  (* left of the wire *)
    else if slice.offset > a then reaches_codomain lower a                  (* right of the wire *)
    else None                                                               (* consumed *)

(* The slices that, below the wires [start, start + len) above [slices],
   take only wires coming from them, by index. Slices left of the block
   shift it; slices inside replace their inputs by their outputs in it.
   [None] if a slice takes some block wires and some others. A slice with
   no inputs at an edge of the block is outside it. *)
let block (slices : ('obj, 'gen_label, 'slice_label) slice list) ~(start : int) ~(len : int) : int list option =
  let rec go idx start len = function
    | [] -> Some []
    | _ when len = 0 -> Some []   (* no block wires left to take *)
    | slice :: lower ->
      let ins, outs = arity slice in
      if slice.offset + ins <= start then go (idx + 1) (start + outs - ins) len lower  (* left *)
      else if slice.offset >= start + len then go (idx + 1) start len lower         (* right *)
      else if start <= slice.offset && slice.offset + ins <= start + len then         (* inside *)
        Option.map (List.cons idx) (go (idx + 1) start (len + outs - ins) lower)
      else None
  in
  go 0 start len slices

(* [block], when the wire right after the block passes every slice
   untouched and stays right next to the block: then it can be moved to the
   block's left. [None] otherwise, including when a slice with no inputs sits
   between the block and the wire. *)
let block_beside (slices : ('obj, 'gen_label, 'slice_label) slice list) ~(start : int) ~(len : int) : int list option =
  let rec go idx start len = function
    | [] -> Some []
    | slice :: lower ->
      let ins, outs = arity slice in
      let wire = start + len in
      if slice.offset + ins <= start then go (idx + 1) (start + outs - ins) len lower  (* left *)
      else if slice.offset > wire then go (idx + 1) start len lower                 (* right of the wire *)
      else if start <= slice.offset && slice.offset + ins <= wire
              && not (ins = 0 && slice.offset = wire) then                         (* inside *)
        Option.map (List.cons idx) (go (idx + 1) start (len + outs - ins) lower)
      else None
  in
  go 0 start len slices

(* Replace the domain wires [start, start + len) by [repl], if they pass
   every slice untouched and side by side: no slice takes one, and none sits
   between two. Slices right of them shift by the change in width. *)
let replace_through (d : ('obj, 'gen_label, 'slice_label) reduction) ~(start : int) ~(len : int)
    (repl : ('obj, 'gen_label) nf_gen list) : ('obj, 'gen_label, 'slice_label) reduction option =
  let delta = List.length repl - len in
  let rec go a = function
    | [] -> Some []
    | slice :: lower ->
      let ins, outs = arity slice in
      if slice.offset + ins <= a then Option.map (List.cons slice) (go (a + outs - ins) lower)  (* left *)
      else if slice.offset >= a + len then Option.map (List.cons (shift delta slice)) (go a lower)  (* right *)
      else None
  in
  Option.map (fun slices -> { domain = splice_word d.domain start len repl; slices }) (go start d.slices)

(* ------------------------------------------------------------------ *)
(* Rewriting a wire where it is made or used                           *)
(* ------------------------------------------------------------------ *)

(** Replace the wires [a, a + n) of the word above slice [k] by [repl], where
  they were produced: in a slice's codomain, or in the domain. Slices on the
  way that lie right of the wires shift by the change in width.
  [None] if the wires come from more than one place, or if [ok] rejects what
  follows them in the producer's output. *)
let rewrite_up ?(ok = fun _ -> true) (nf_red : ('obj, 'gen_label, 'slice_label) reduction) k a n
    (repl : ('obj, 'gen_label) nf_gen list) : ('obj, 'gen_label, 'slice_label) reduction option =
  let delta = List.length repl - n in
  let rewrite (word : ('obj, 'gen_label) nf_word) pos =
    if ok (List.drop (pos + n) word.gens) then Some (splice_word word pos n repl)
    else None
  in
  (* slices above [k], bottom-up; [a] is the wires' position below the current slice *)
  let rec go a = function
    | [] ->
      let+ domain = rewrite nf_red.domain a in
      (domain, [])
    | (slice : ('obj, 'gen_label, 'slice_label) slice) :: higher ->
      let ins, outs = arity slice in
      if slice.offset + outs <= a then
        (* left of the wires: above it, they are [ins - outs] further *)
        let+ domain, h = go (a + ins - outs) higher in
        (domain, slice :: h)
      else if slice.offset >= a + n then
        (* right of the wires: shifts *)
        let+ domain, h = go a higher in
        (domain, shift delta slice :: h)
      else if slice.offset <= a && a + n <= slice.offset + outs then
        (* produced by this slice *)
        let+ codomain = rewrite slice.codomain (a - slice.offset) in
        (nf_red.domain, { slice with codomain } :: higher)
      else None
  in
  let+ domain, higher = go a (List.rev (List.take k nf_red.slices)) in
  { domain; slices = List.rev higher @ List.drop k nf_red.slices }

(** Replace the wire at position [i] of the codomain of [nf_red] by [repl],
  where it is produced. [repl] must be the same 1-cell. A single wire always
  has one producer. *)
let expand_upper (nf_red : ('obj, 'gen_label, 'slice_label) reduction) (i : int)
    (repl : ('obj, 'gen_label) nf_gen list) : ('obj, 'gen_label, 'slice_label) reduction =
  Option.get (rewrite_up nf_red (List.length nf_red.slices) i 1 repl)

(** The mirror of [rewrite_up]: follow the wires [a, a + n) of the word above
  slice [k] down to the slice that consumes them, which then takes
  [List.length repl - n] more inputs. Slices on the way that lie right of the
  wires shift by that change. The wires themselves are replaced by the caller,
  where they are produced. [None] if they go to more than one place. *)
let rewrite_down (nf_red : ('obj, 'gen_label, 'slice_label) reduction) k a n
    (repl : ('obj, 'gen_label) nf_gen list) : ('obj, 'gen_label, 'slice_label) reduction option =
  let delta = List.length repl - n in
  (* slices from [k] down; [a] is the wires' position above the current slice *)
  let rec go a = function
    | [] -> Some []  (* the wires reach the codomain *)
    | (slice : ('obj, 'gen_label, 'slice_label) slice) :: lower ->
      let ins, outs = arity slice in
      if slice.offset + ins <= a then
        (* left of the wires: below it, they are [outs - ins] further *)
        let+ lower = go (a + outs - ins) lower in
        slice :: lower
      else if slice.offset >= a + n then
        (* right of the wires: shifts *)
        let+ lower = go a lower in
        shift delta slice :: lower
      else if slice.offset <= a && a + n <= slice.offset + ins then
        (* consumed by this slice *)
        Some ({ slice with inputs = slice.inputs + delta } :: lower)
      else None
  in
  let+ lower = go a (List.drop k nf_red.slices) in
  { nf_red with slices = List.take k nf_red.slices @ lower }

(** Replace the wire at position [j] of the domain of [nf_red] by [repl], and
  let its consumer take the extra wires. [repl] must be the same 1-cell. A
  single wire always goes to one place. *)
let expand_lower (nf_red : ('obj, 'gen_label, 'slice_label) reduction) (j : int)
    (repl : ('obj, 'gen_label) nf_gen list) : ('obj, 'gen_label, 'slice_label) reduction =
  let lowered = Option.get (rewrite_down nf_red 0 j 1 repl) in
  { lowered with domain = splice_word lowered.domain j 1 repl }

(** Vertical composition of diagrams whose cut words are the same 1-cell but
  not the same word. Where the words first differ, [fix upper lower] (the
  rest of each word from there) says which side to expand: [`Upper repl]
  writes the upper side's wire as [repl], [`Lower repl] the lower side's.
  Repeats until the words agree, then concatenates. *)
let rec align fix (d1 : ('obj, 'gen_label, 'slice_label) reduction) (d2 : ('obj, 'gen_label, 'slice_label) reduction) :
    ('obj, 'gen_label, 'slice_label) reduction =
  let rec first_mismatch i = function
    | g1 :: upper, g2 :: lower when g1 = g2 -> first_mismatch (i + 1) (upper, lower)
    | [], [] -> None
    | upper, lower -> Some (i, upper, lower)
  in
  match first_mismatch 0 ((codomain d1).gens, d2.domain.gens) with
  | None -> concat d1 d2
  | Some (i, upper, lower) -> (
    match fix upper lower with
    | `Upper repl -> align fix (expand_upper d1 i repl) d2
    | `Lower repl -> align fix d1 (expand_lower d2 i repl))

(* ------------------------------------------------------------------ *)
(* Interchange (Delpeuch & Vicary 2022)                              *)
(*                                                                     *)
(* Works on any list of slices. It only needs each generator's arity:  *)
(* how many wires it consumes and produces.                            *)
(* ------------------------------------------------------------------ *)

(* A gap between wires: gap [gap] of the cut after [level] slices, so
   level 0 is the source and gap 0 is left of every wire. Comments write
   it (h, k). Compared field by field, spots are ordered top to bottom,
   then left to right. *)
type spot = { level: int; gap: int }

(* Slice h sits between level h and level h + 1: its inputs are at level
   h, its outputs at level h + 1. *)
let above level = level - 1   (* the slice whose outputs are at [level] *)
let below h = h + 1           (* the level holding slice h's outputs *)

(* The structural tree (DV Sec. 6, App. A): a complete invariant for
   exchanges. Built inside [normalize_interchange] to place scalars
   canonically, then dropped.

   A component is one piece in right normal form with the faces it
   encloses. At the root the piece is the part attached to the boundary
   (it may have no slices); below the root it is a scalar, whose domain
   is an identity word. [faces] holds the piece's non-empty faces, each
   named by its first spot (see [face_find]) and sorted by it. *)
type ('obj, 'gen_label, 'slice_label) component = {
  piece: ('obj, 'gen_label, 'slice_label) reduction;
  faces: (spot * ('obj, 'gen_label, 'slice_label) face) list;
}

(* The scalars floating in one face, sorted with [compare]. A sorted list
   rather than a Set: order does not matter, but repeats do (α • α ≢ α). *)
and ('obj, 'gen_label, 'slice_label) face = ('obj, 'gen_label, 'slice_label) component list

type ('obj, 'gen_label, 'slice_label) structural_tree = ('obj, 'gen_label, 'slice_label) component


(* Who produced a wire: the boundary (source wires) or slice h. *)
type owner = Boundary | Slice of int

(* What [walk] learns. [owners.(h)] names each wire at level h by its
   owner. [comp] maps an owner to its component, named by the component's
   least owner. Constant constructors come first in [compare], so the
   boundary's component is always [Boundary]. *)
type scan = { owners: owner list array; comp: owner -> owner }

(* Walk [d] top to bottom, joining each slice to the owners of its
   inputs, and the boundary to the owners of the target. *)
let walk (d : ('obj, 'gen_label, 'slice_label) reduction) : scan =
  let n = List.length d.slices in
  let owners = Array.make (n + 1) (List.map (fun _ -> Boundary) d.domain.gens) in
  let uf : owner Union_find.t = Union_find.create () in
  List.iteri
    (fun h s ->
      let ins, outs = arity s in
      List.iter (Union_find.union uf (Slice h)) (List.take ins (List.drop s.offset owners.(h)));
      owners.(h + 1) <-
        List.take s.offset owners.(h) @ List.init outs (fun _ -> Slice h) @ List.drop (s.offset + ins) owners.(h))
    d.slices;
  List.iter (Union_find.union uf Boundary) owners.(n);
  { owners; comp = Union_find.find uf }

(* Def. 2.15: every slice is connected to the boundary, or all slices are
   connected to each other. Right exchange terminates on such diagrams;
   on others (e.g. two scalars 1 ⇝ 1) it can swap forever. *)
let is_boundary_connected (d : ('obj, 'gen_label, 'slice_label) reduction) : bool =
  let { comp; _ } = walk d in
  List.for_all (fun h -> comp (Slice h) = comp (Slice 0)) (List.init (List.length d.slices) Fun.id)

(* Defs 1.13–1.14: a right exchange swaps [upper] and the slice [lower]
   right below it when [lower] lies entirely to the left of [upper]'s
   outputs. [lower] moves up and keeps its offset; [upper] moves down and
   shifts by how much [lower] changes the width. *)
let can_exchange (upper : ('obj, 'gen_label, 'slice_label) slice) (lower : ('obj, 'gen_label, 'slice_label) slice) : bool =
  let lower_ins, _ = arity lower in
  upper.offset >= lower.offset + lower_ins

let exchange (upper : ('obj, 'gen_label, 'slice_label) slice) (lower : ('obj, 'gen_label, 'slice_label) slice) : ('obj, 'gen_label, 'slice_label) slice * ('obj, 'gen_label, 'slice_label) slice =
  let lower_ins, lower_outs = arity lower in
  (lower, shift (lower_outs - lower_ins) upper)

(* Apply the first right exchange from the top, if any. *)
let rec exchange_once (slices : ('obj, 'gen_label, 'slice_label) slice list) : ('obj, 'gen_label, 'slice_label) slice list option =
  match slices with
  | upper :: lower :: rest when can_exchange upper lower ->
    let lower', upper' = exchange upper lower in
    Some (lower' :: upper' :: rest)
  | s :: rest -> Option.map (List.cons s) (exchange_once rest)
  | [] -> None

(* ------------------------------------------------------------------ *)
(* Diagrams that are not boundary-connected (DV Sec. 6, App. A)        *)
(*                                                                     *)
(* A face is a class of spots (see [spot]); a component is a class of  *)
(* slices joined by wires. Gap k at level h is left of wire k, so gap  *)
(* (width h) is the rightmost.                                         *)
(* ------------------------------------------------------------------ *)

(* The faces of [d], as a [find] from spots to their face. Across slice h, a spot left of its inputs continues to the
   same gap below, and a spot right of them to the gap right of its
   outputs; spots between its inputs end there and spots between its
   outputs start there. Union_find roots are least elements, so a face's
   root is its first spot scanning top to bottom, left to right. *)
let face_find (d : ('obj, 'gen_label, 'slice_label) reduction) : spot -> spot =
  let uf : spot Union_find.t = Union_find.create () in
  let step (h, width) s =
    let ins, outs = arity s in
    let width' = width - ins + outs in
    for k' = 0 to width' do
      let below = { level = h + 1; gap = k' } in
      if k' <= s.offset then Union_find.union uf below { level = h; gap = k' };
      if k' >= s.offset + outs then Union_find.union uf below { level = h; gap = k' - outs + ins }
    done;
    (h + 1, width')
  in
  ignore (List.fold_left step (0, List.length d.domain.gens) d.slices);
  Union_find.find uf

(* The components of [d], each as a diagram of its own: the boundary
   part first, then the scalars in order of their top slice. A component
   keeps its slices in order, each tagged with its index in [d], with
   offsets that count only its own wires. The boundary part keeps [d]'s
   source (it may have no slices); a scalar starts from the identity on
   the object of the region it sits in. *)
type 'slice_label component_label = { origin: int; original: 'slice_label }   (* origin: the slice's index in [d] *)

let components (d : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label component_label) reduction list =
  let { owners; comp } = walk d in
  let extract c =
    let project h (s : ('obj, 'gen_label, 'slice_label) slice) =
      if comp (Slice h) <> c then None
      else
        let left = List.take s.offset owners.(h) in
        Some { s with label = { origin = h; original = s.label }; offset = List.length (List.filter (fun o -> comp o = c) left) }
    in
    let slices = List.filter_map Fun.id (List.mapi project d.slices) in
    let domain =
      if c = Boundary then d.domain
      else
        let top = (List.hd slices).label.origin in
        let w = codomain { d with slices = List.take top d.slices } in
        match List.nth_opt w.gens (List.nth d.slices top).offset with
        | Some g -> identity_word g.domain
        | None -> identity_word w.codomain
    in
    { domain; slices }
  in
  let scalars = List.init (List.length d.slices) (fun h -> comp (Slice h)) |> List.sort_uniq compare |> List.filter (( <> ) Boundary) in
  extract Boundary :: List.map extract scalars

(* [s], a closed diagram (no source or target wires), put into [d] at a
   spot: after [level] slices, in gap [gap]. Up to exchanges, any spot of
   the same face gives the same diagram (DV Lemma A.26). *)
let inject (d : ('obj, 'gen_label, 'slice_label) reduction) ({ level; gap } : spot) (s : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  { d with slices = List.take level d.slices @ List.map (shift gap) s.slices @ List.drop level d.slices }

(* The structural tree of [d]. Components are found with one union-find
   over owners, faces with another over spots.
   Each non-root component is a scalar: its topmost slice has no inputs,
   and the face of the spot left of that slice is where it floats. That
   face's root is either a source spot (the face belongs to the boundary
   part) or a spot between the outputs of some slice j (it belongs to j's
   component, right of one of j's output wires). *)
let structural_tree (d : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) structural_tree =
  let slices = Array.of_list d.slices in
  let components = components d in
  let tagged j s = s.label.origin = j in
  (* each scalar: its index, the index of the component it floats in, and
     the first spot of its face. A first spot on the source makes it a
     face of the boundary part (component 0); otherwise it lies between
     the outputs of slice h - 1 and is a face of that slice's component. *)
  let find_face = face_find d in
  let scalars =
    List.mapi
      (fun i p ->
        let top = (List.hd p.slices).label.origin in
        let first = find_face { level = top; gap = slices.(top).offset } in
        let parent =
          if first.level = 0 then 0
          else Option.get (List.find_index (fun q -> List.exists (tagged (above first.level)) q.slices) components)
        in
        (i + 1, parent, first))
      (List.tl components)
  in
  let rec build i : ('obj, 'gen_label, 'slice_label) component =
    let raw = List.nth components i in
    let normal = saturate exchange_once raw.slices in
    let piece = { domain = raw.domain; slices = List.map (fun s -> { s with label = s.label.original }) normal } in
    let find = face_find piece in
    (* a first spot of [d] as a face of [piece]: source spots stay put,
       others move with slice h - 1, found again by its tag *)
    let relocate { level; gap } =
      if level = 0 then find { level = 0; gap }
      else
        (* [p] is the new position of the slice that owns the face *)
        let p = Option.get (List.find_index (tagged (above level)) normal) in
        let new_slice = List.nth normal p in
        let old_slice = slices.(above level) in
        find { level = below p; gap = new_slice.offset + gap - old_slice.offset }
    in
    let children = List.filter_map (fun (i', parent, f) -> if parent <> i then None else Some (relocate f, build i')) scalars in
    let faces =
      List.map
        (fun f -> (f, List.sort compare (List.filter_map (fun (f', t) -> if f' = f then Some t else None) children)))
        (List.sort_uniq compare (List.map fst children))
    in
    { piece; faces }
  in
  build 0

(* A tree as one diagram: each face's scalars injected at the face's
   first spot. Folding from the right injects the last spots first, so
   the spots still to come keep their meaning, and the result reads top
   to bottom in the order of [faces]. *)
let rec flatten (t : ('obj, 'gen_label, 'slice_label) component) : ('obj, 'gen_label, 'slice_label) reduction =
  List.fold_right
    (fun (spot, scalars) d -> List.fold_right (fun c d -> inject d spot (flatten c)) scalars d)
    t.faces t.piece

(* Boundary-connected diagrams: apply right exchanges until none applies
   (Thm 4.2: the result is unique). Others: build the structural tree,
   which normalizes each component the same way, and read it back as
   slices with every scalar in a canonical place. Equal diagrams give the
   same tree (App. A), so the same slices. The result is not a right
   normal form: do not apply exchanges to it. *)
let normalize_interchange (d : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  if is_boundary_connected d then { d with slices = saturate exchange_once d.slices }
  else flatten (structural_tree d)
