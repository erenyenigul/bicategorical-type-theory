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

let empty : signature = []

let sort_name : entry -> string = function
  | Type _ -> "type"
  | Substitution _ -> "substitution"
  | SubstitutionReduction _ -> "substitution reduction"
  | Term _ -> "term"
  | TermReduction _ -> "term reduction"

let mem (sgn: signature) (name: string) : bool =
  List.mem_assoc name sgn

(* Sorted lookups; raise [CheckError] when the name is unbound or of another sort. *)

let find (sgn: signature) (name: string) : entry =
  match List.assoc_opt name sgn with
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
