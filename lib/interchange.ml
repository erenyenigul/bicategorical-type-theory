open Nf

(* ------------------------------------------------------------------ *)
(* Interchange (Delpeuch & Vicary 2022)                                *)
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
    let ins, outs = arity_of_slice s in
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
  let lower_ins, _ = arity_of_slice lower in
  upper.offset >= lower.offset + lower_ins

let exchange (upper : ('obj, 'gen_label, 'slice_label) slice) (lower : ('obj, 'gen_label, 'slice_label) slice) : ('obj, 'gen_label, 'slice_label) slice * ('obj, 'gen_label, 'slice_label) slice =
  let lower_ins, lower_outs = arity_of_slice lower in
  (lower, { upper with offset = upper.offset + lower_outs - lower_ins })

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
let normalize (d : ('obj, 'gen_label, 'slice_label) reduction) : ('obj, 'gen_label, 'slice_label) reduction =
  let rec loop slices =
    match exchange_once slices with
    | Some slices' -> loop slices'
    | None -> slices
  in
  if is_boundary_connected d then { d with slices = loop d.slices }
  else raise (Errors.CheckError (Errors.Unsupported "diagram is not boundary-connected"))
