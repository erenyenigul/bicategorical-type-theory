(* String diagrams, generic in their objects and labels: words of
   generators (1-cells) and diagrams of slices (2-cells), their operations,
   and normalization modulo interchange. Nothing here is specific to the
   type theory. *)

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
