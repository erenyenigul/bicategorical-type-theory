(* What the parser produces: expressions without sorts. Whether [f ; g]
   composes substitutions or terms is decided later, in [Elab], from what
   the names are declared as. *)

type expr =
  | Name of string
  | Seq of expr * expr            (* a ; b      1-cell composition, a then b *)
  | VComp of expr * expr          (* a • b      vertical composition *)
  | LWhisker of expr * expr       (* a ◁ b *)
  | RWhisker of expr * expr       (* a ▷ b *)
  | Subst of expr * expr          (* a[s] *)
  | Ctx of expr list              (* [A, B]     the types of a context, from empty *)
  | Extend of expr * expr         (* Γ.S        a context extended by a type *)
  | Id of expr                    (* id(x) *)
  | Pi of expr                    (* π(S) *)
  | Map of expr * expr            (* map(T, ρ) *)
  | Ext of expr                   (* ext(t)     Γ.t or Γ.r *)

(* The right-hand side of [gen x : …]. *)
type decl =
  | Type of expr option           (* type, or type over a context *)
  | Cell of expr * expr           (* a -> b     substitution or term *)
  | Reduction of expr * expr      (* a => b     substitution or term reduction *)

type check =
  | Formed of expr                (* #check a *)
  | Equal of expr * expr          (* #check a = b *)
  | Distinct of expr * expr       (* #check a != b *)

type desc =
  | Gen of string list * decl
  | Let of string * expr
  | Check of check

(* [span]: the command's offsets in the source, to print it back. *)
type command = { line : int; span : int * int; desc : desc }
