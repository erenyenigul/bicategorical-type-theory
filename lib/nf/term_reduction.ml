(* 2-cells between terms: diagrams of term reductions. *)

open Data
open Signature
open Option_syntax

(* ------------------------------------------------------------------ *)
(* Substitution *)

let subst_slice (conn : connectivity) (slice : nf_term_reduction_slice) (sub : nf_substitution) :
    nf_term_reduction_slice =
  (* offsets unchanged: each generator maps to one generator *)
  if Diagram.is_id_word sub then slice
  else
    { slice with
      label = { slice.label with sub = Substitution.compose sub slice.label.sub };
      codomain = Term.subst conn slice.codomain sub }

let subst (conn : connectivity) (red : nf_term_reduction) (sub : nf_substitution) : nf_term_reduction =
  if Diagram.is_id_word sub then red
  else
    { domain = Term.subst conn red.domain sub;
      slices = List.map (fun s -> subst_slice conn s sub) red.slices }

(* ------------------------------------------------------------------ *)
(* Γ.r : Γ.t ⇝ Γ.t', a substitution reduction *)

let extend_con (red : nf_term_reduction) : nf_substitution_reduction =
  {
    domain = Term.extend_con red.domain;
    slices = List.map (fun (slice : nf_term_reduction_slice) : nf_substitution_reduction_slice ->
      { offset = slice.offset;
        label = RedExt slice.label;
        (* one extension wire per term generator *)
        inputs = slice.inputs;
        codomain = Term.extend_con slice.codomain }) red.slices;
  }

(* ------------------------------------------------------------------ *)
(* Normal form *)

(* A block node τ[s] as τ[s'], one wire further right. [None] if its
   substitution is not [s]. *)
let resubst_node (conn : connectivity) (s : nf_substitution) (s' : nf_substitution)
    (slice : nf_term_reduction_slice) : nf_term_reduction_slice option =
  if slice.label.sub <> s then None
  else
    Some (Diagram.shift 1
      { slice with
        label = { slice.label with sub = s' };
        codomain = Term.subst conn slice.label.decl_codomain s' })

(* [resubst_node] on the slices at the indices [block], all or nothing. *)
let resubst_block conn s s' (block : int list) (slices : nf_term_reduction_slice list) :
    nf_term_reduction_slice list option =
  let rec go i = function
    | [] -> Some []
    | slice :: rest ->
      let* rest = go (i + 1) rest in
      if List.mem i block then
        let+ slice = resubst_node conn s s' slice in
        slice :: rest
      else Some (slice :: rest)
  in
  go 0 slices

(** rew-red at the map wire [m] of the domain:
    τ[s] ▷ map T ρ  ≡  map S ρ ◁ τ[s']     (Γ ⊢ τ : t ⇝ t', ρ : s ⇝ s' : Δ → Γ)
  t[s] is the k wires right before the map, for the least k that works: the
  map passes them one at a time by rew-tm (becoming map S ρ), and the block
  below them, whose nodes must all be under s, goes to s' and shifts right
  by one. The map wire must pass every node untouched, right next to the
  block. *)
let slide_at (conn : connectivity) (d : nf_term_reduction) (m : int) : nf_term_reduction option =
  match (List.nth d.domain.gens m).label with
  | Gen _ -> None
  | RedMap (ty_T, rho) ->
    let s = Substitution.cancel rho.domain in
    let s' = Substitution.cancel (Diagram.codomain rho) in
    (* the map, as [ty], has passed the wires (m - k, m), now [moved] *)
    let rec go k ty moved =
      if k > m then None
      else
        match Term.rew_tm (List.nth d.domain.gens (m - k)) ty rho with
        | Some [ ({ label = RedMap (ty', _); _ } as map); g' ] ->
          let moved = g' :: moved in
          let slid =
            let* block = Diagram.block_beside d.slices ~start:(m - k) ~len:k in
            let+ slices = resubst_block conn s s' block d.slices in
            { domain = Diagram.splice_word d.domain (m - k) (k + 1) (map :: moved); slices }
          in
          if Option.is_some slid then slid else go (k + 1) ty' moved
        | _ -> None
    in
    go 1 ty_T []

(** map-comp at the domain wires [m], [m + 1]: two maps over the same type
    that pass every node untouched and side by side are one wire,
    map T ρ · map T τ  →  map T (ρ • τ). *)
let merge_at (conn : connectivity) (d : nf_term_reduction) (m : int) : nf_term_reduction option =
  match List.nth_opt d.domain.gens m, List.nth_opt d.domain.gens (m + 1) with
  | Some { label = RedMap (ty, rho); _ }, Some { label = RedMap (ty', tau); _ } when ty = ty' ->
    let composed = Substitution_reduction.(normalize conn (compose rho tau)) in
    Diagram.replace_through d ~start:m ~len:2 (Term.map ty composed).gens
  | _ -> None

(** rew-red and map-comp on the domain until neither applies: maps move
    left and merge. Terminates: a slide moves a map left, a merge removes
    one. *)
let slide_maps (conn : connectivity) : nf_term_reduction -> nf_term_reduction =
  let step (d : nf_term_reduction) =
    let positions = List.init (List.length d.domain.gens) Fun.id in
    match List.find_map (slide_at conn d) positions with
    | Some _ as slid -> slid
    | None -> List.find_map (merge_at conn d) positions
  in
  Diagram.saturate step

(* The maps at the head of [gens] that merge (map-comp) to the single map at
   the head of [word], if there are at least two. *)
let merging_maps (conn : connectivity) (word : nf_term_gen list) (gens : nf_term_gen list) : nf_term_gen list option =
  match word with
  | [] | { label = Gen _; _ } :: _ -> None
  | ({ label = RedMap (ty, _); _ } as m) :: _ ->
    (* [acc] is the reduction the maps taken so far merge to, [taken] those maps *)
    let rec go (acc : nf_substitution_reduction) (taken : nf_term_gen list) : nf_term_gen list -> nf_term_gen list option = function
      | ({ label = RedMap (ty', tau); _ } as g) :: rest when ty' = ty ->
        let acc = Substitution_reduction.(normalize conn (compose acc tau)) in
        let taken = g :: taken in
        if (Term.map ty acc).gens = [ m ] then Some (List.rev taken) else go acc taken rest
      | _ -> None
    in
    (match gens with
     | ({ label = RedMap (ty', rho); _ } as g) :: rest when ty' = ty -> go rho [ g ] rest
     | _ -> None)

(* Vertical composition. Each side's maps are slid first, so the words at
   the cut mostly agree: one side may have t[s]·map T ρ where the other has
   map S ρ·t[s']. Where they still differ, one side has a map that a node on
   the other side keeps from merging, map T (ρ • τ) against map T ρ · map T τ:
   the single map is expanded, at its producer above the cut or where it goes
   below it. *)
let compose (conn : connectivity) (d1 : nf_term_reduction) (d2 : nf_term_reduction) : nf_term_reduction =
  let split upper lower =
    match merging_maps conn upper lower with
    | Some maps -> `Upper maps
    | None -> (
      match merging_maps conn lower upper with
      | Some maps -> `Lower maps
      | None ->
        Errors.raise_check_error
          (Unsupported "the words at a vertical cut of term reductions differ by more than sliding and merging maps"))
  in
  Diagram.align split (slide_maps conn d1) (slide_maps conn d2)

let normalize (conn : connectivity) (d : nf_term_reduction) : nf_term_reduction =
  Diagram.normalize_interchange (slide_maps conn d)
