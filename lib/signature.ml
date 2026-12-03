open Syntax
open Errors

(* A declaration gives a generator its boundary. *)
type entry =
  | Type of context                                (* Γ₀ ⊢ X type *)
  | Substitution of context * context              (* Δ ⊢ s : Γ *)
  | SubstitutionReduction of substitution * substitution  (* Δ ⊢ ρ : s ⇝ s' : Γ *)
  | Term of context * ty * ty                      (* Γ | S ⊢ t : T *)
  | TermReduction of term * term                   (* Γ | S ⊢ ρ : t ⇝ t' : T *)

(* In declaration order. Names are unique across all sorts. *)
type signature = (string * entry) list

type connectivity = {
  pi_in_reduction_boundary : bool; (* nodes may read hidden terms *)
  representative : (string * string) list; 
}

(* A signature that passed [Check.check_signature], with what is computed
   from it once. *)
type checked_signature = {
  entries: signature;
  connectivity: connectivity;
}

let empty : signature = []

let sort_name : entry -> string = function
  | Type _ -> "type"
  | Substitution _ -> "substitution"
  | SubstitutionReduction _ -> "substitution reduction"
  | Term _ -> "term"
  | TermReduction _ -> "term reduction"

let mem (sgn: checked_signature) (name: string) : bool =
  List.mem_assoc name sgn.entries

(* Sorted lookups; raise [CheckError] when the name is unbound or of another sort. *)

let find (sgn: checked_signature) (name: string) : entry =
  match List.assoc_opt name sgn.entries with
  | Some e -> e
  | None -> raise (CheckError (UnboundName name))

let wrong_sort name expected found =
  raise (CheckError (WrongSort { name; expected; found = sort_name found }))

let lookup_type sgn name : context =
  match find sgn name with
  | Type ctx -> ctx
  | e -> wrong_sort name "type" e

let lookup_substitution sgn name : context * context =
  match find sgn name with
  | Substitution (dom, cod) -> (dom, cod)
  | e -> wrong_sort name "substitution" e

let lookup_substitution_reduction sgn name : substitution * substitution =
  match find sgn name with
  | SubstitutionReduction (s, s') -> (s, s')
  | e -> wrong_sort name "substitution reduction" e

let lookup_term sgn name : context * ty * ty =
  match find sgn name with
  | Term (ctx, dom, cod) -> (ctx, dom, cod)
  | e -> wrong_sort name "term" e

let lookup_term_reduction sgn name : term * term =
  match find sgn name with
  | TermReduction (t, t') -> (t, t')
  | e -> wrong_sort name "term reduction" e

let has_pi (sub: substitution) : bool =
  let rec aux : (substitution->bool) = function
    | Id _ -> false
    | Var _ -> false
    | Compose (s1, s2) -> aux s1 || aux s2
    | Weaken _ -> true
    | ExtendConTm _ -> false
  in aux sub


(* ------------------------------------------------------------------ *)
(* Connectivity of hidden terms *)

(* Some declared substitution reduction has π in its boundary. Only then
   can a node read a hidden term (ingredient A). *)
let pi_in_reduction_boundary (sgn: signature) : bool =
  List.exists (fun (_, entry) ->
    match entry with
    | SubstitutionReduction (s, s') -> has_pi s || has_pi s'
    | _ -> false
  ) sgn

(* Term generators connected by declared term reductions between single
   generators (Var ⇝ Var), each mapped to the least name of its class.
   Reductions between longer terms are not used here. *)
let representatives_of (sgn: signature) : (string * string) list =
  (* Union-find. [union] makes the smaller root the parent, so every root is
     the least name of its class, whatever the order of declarations. *)
  let parent : (string, string) Hashtbl.t = Hashtbl.create 16 in
  let rec find x =
    match Hashtbl.find_opt parent x with
    | None -> x
    | Some p when p = x -> x
    | Some p ->
        let root = find p in
        Hashtbl.replace parent x root;   (* path compression *)
        root
  in
  let union a b =
    let ra = find a and rb = find b in
    if ra < rb then Hashtbl.replace parent rb ra
    else if rb < ra then Hashtbl.replace parent ra rb
  in
  let edges =
    List.filter_map (fun (_, entry) ->
      match entry with
      | TermReduction (Var a, Var b) -> Some (a, b)
      | _ -> None) sgn
  in
  List.iter (fun (a, b) -> union a b) edges;
  let names = List.sort_uniq compare (List.concat_map (fun (a, b) -> [ a; b ]) edges) in
  List.map (fun n -> (n, find n)) names

let connectivity_of (sgn: signature) : connectivity =
  { pi_in_reduction_boundary = pi_in_reduction_boundary sgn; representative = representatives_of sgn }

(* The representative of a term generator's class; a name that no
   reduction mentions is its own. *)
let representative (sgn: checked_signature) (name: string) : string =
  Option.value ~default:name (List.assoc_opt name sgn.connectivity.representative)

(* The first term reduction that is not between single generators. *)
let non_single_term_reduction (sgn: signature) : string option =
  List.find_map (fun (name, entry) ->
    match entry with
    | TermReduction (Var _, Var _) -> None
    | TermReduction _ -> Some name
    | _ -> None) sgn
