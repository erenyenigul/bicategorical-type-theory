(* The checker's syntax back in the language's notation, with the fewest
   parentheses that parse back the same. Levels follow parser.mly:
   1 •   2 ◁ (right)   3 ▷ (left)   4 ; (left)   5 a[s]   6 atoms. *)

open Syntax

let paren need s = if need then "(" ^ s ^ ")" else s

let rec context (g : context) : string =
  let rec types = function Nil -> [] | Extend (t, g) -> ty t :: types g in
  "[" ^ String.concat ", " (List.rev (types g)) ^ "]"

and ty : ty -> string = function
  | BaseTy x -> x
  | SubTy (t, s) -> ty t ^ "[" ^ substitution s ^ "]"

(* [lvl]: the loosest operator allowed here without parentheses. *)
and substitution ?(lvl = 0) : substitution -> string = function
  | Id g -> "id" ^ context g
  | Var x -> x
  | Compose (a, b) -> paren (lvl > 4) (substitution ~lvl:4 a ^ " ; " ^ substitution ~lvl:5 b)
  | Weaken (_, t) -> "π(" ^ ty t ^ ")"
  | ExtendConTm t -> "ext(" ^ term t ^ ")"

and substitution_reduction ?(lvl = 0) : substitution_reduction -> string = function
  | Id s -> "id(" ^ substitution s ^ ")"
  | Var x -> x
  | Compose (a, b) -> paren (lvl > 1) (substitution_reduction ~lvl:1 a ^ " • " ^ substitution_reduction ~lvl:2 b)
  | LeftWhisker (s, r) -> paren (lvl > 2) (substitution ~lvl:3 s ^ " ◁ " ^ substitution_reduction ~lvl:2 r)
  | RightWhisker (r, s) -> paren (lvl > 3) (substitution_reduction ~lvl:3 r ^ " ▷ " ^ substitution ~lvl:4 s)
  | ExtendConRed r -> "ext(" ^ term_reduction r ^ ")"

and term ?(lvl = 0) : term -> string = function
  | Id (_, t) -> "id(" ^ ty t ^ ")"
  | Var x -> x
  | Compose (a, b) -> paren (lvl > 4) (term ~lvl:4 a ^ " ; " ^ term ~lvl:5 b)
  | SubTm (t, s) -> term ~lvl:5 t ^ "[" ^ substitution s ^ "]"
  | Map (t, r) -> "map(" ^ ty t ^ ", " ^ substitution_reduction r ^ ")"

and term_reduction ?(lvl = 0) : term_reduction -> string = function
  | Id t -> "id(" ^ term t ^ ")"
  | Var x -> x
  | Compose (a, b) -> paren (lvl > 1) (term_reduction ~lvl:1 a ^ " • " ^ term_reduction ~lvl:2 b)
  | LeftWhisker (t, r) -> paren (lvl > 2) (term ~lvl:3 t ^ " ◁ " ^ term_reduction ~lvl:2 r)
  | RightWhisker (r, t) -> paren (lvl > 3) (term_reduction ~lvl:3 r ^ " ▷ " ^ term ~lvl:4 t)
  | SubRed (r, s) -> term_reduction ~lvl:5 r ^ "[" ^ substitution s ^ "]"
