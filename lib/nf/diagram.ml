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

let rec saturate (f: ('obj, 'gen_label, 'slice_label) reduction -> ('obj, 'gen_label, 'slice_label) reduction option) (red : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  match f red with
  | Some red' -> saturate f red'
  | None -> red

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

(* Def. 2.15: every slice is connected to the boundary, or all slices are
   connected to each other. Right exchange terminates on such diagrams;
   on others (e.g. two scalars 1 ⇝ 1) it can swap forever.

   Union-find over slices 0..n-1 and the boundary n. *)
let is_boundary_connected (d : ('obj, 'gen_label, 'slice_label) reduction) : bool =
  let n = List.length d.slices in
  let boundary = n in
  let parent = Array.init (n + 1)  Fun.id in
  let rec find v = if parent.(v) = v then v else find parent.(v) in
  let union a b = parent.(find a) <- find b in
  let step (k, cut) s =
    let ins, outs = arity s in
    List.iter (union k) (List.take ins (List.drop s.offset cut));
    let cut =
      List.take s.offset cut
      @ List.init outs (fun _ -> k)
      @ List.drop (s.offset + ins) cut
    in
    (k + 1, cut)
  in
  let source = List.map (fun _ -> boundary) d.domain.gens in
  let _, target = List.fold_left step (0, source) d.slices in
  List.iter (union boundary) target;
  List.for_all (fun k -> find k = find 0) (List.init n Fun.id)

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

(* Apply right exchanges until none applies (Thm 4.2: the result is unique
   for boundary-connected diagrams). Other diagrams are rejected. *)
let normalize_interchange (d : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  let rec loop slices =
    match exchange_once slices with
    | Some slices' -> loop slices'
    | None -> slices
  in
  if is_boundary_connected d then { d with slices = loop d.slices }
  else raise (Errors.CheckError (Errors.Unsupported "diagram is not boundary-connected"))
