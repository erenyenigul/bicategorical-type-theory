
type entry =
  | Substitution of (Syntax.context * Syntax.context)
  | SubstitutionReduction of (Syntax.substitution * Syntax.substitution)
  | Term of (Syntax.term * Syntax.term)
  | TermReduction of (Syntax.term * Syntax.term)

type signature = (string * entry) list

let empty = []

let lookup (sgn: signature) (name: string): entry option =
  List.assoc_opt name sgn

let add (sgn: signature) (name: string) (entry: entry): signature =
  (name, entry) :: sgn