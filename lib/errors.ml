type type_error =
  | ContextMismatch of { location : string option }
  | SubstitutionMismatch of { location : string option }
  | SubstitutionReductionMismatch of { location : string option }
  | TypeMismatch of { location : string option }
  | TermMismatch of { location : string option }
  | TermReductionMismatch of { location : string option }
  | UnboundName of string                 (* name not declared in the signature *)
  | WrongSort of { name : string; expected : string; found : string }
  | DuplicateDeclaration of string        (* name declared twice in the signature *)
  | OutsideDecidableFragment of string    (* a term reduction that makes equality undecidable *)
  | Unsupported of string  (* the checker cannot decide this input *)

exception CheckError of type_error

let string_of_type_error error =
  let at = function
    | Some loc -> " (" ^ String.uncapitalize_ascii loc ^ ")"
    | None -> ""
  in
  match error with
  | ContextMismatch { location } -> "Context mismatch" ^ at location
  | SubstitutionMismatch { location } -> "Substitution mismatch" ^ at location
  | SubstitutionReductionMismatch { location } -> "Substitution reduction mismatch" ^ at location
  | TypeMismatch { location } -> "Type mismatch" ^ at location
  | TermMismatch { location } -> "Term mismatch" ^ at location
  | TermReductionMismatch { location } -> "Term reduction mismatch" ^ at location
  | UnboundName name -> "Unbound name " ^ name
  | WrongSort { name; expected; found } ->
      Printf.sprintf "%s is declared as a %s, but used as a %s" name found expected
  | DuplicateDeclaration name -> "Duplicate declaration of " ^ name
  | OutsideDecidableFragment name ->
      "The term reduction " ^ name ^ " is not between single generators, while some \
       declared substitution reduction has π in its boundary; equality of 2-cells \
       is then not known to be decidable"
  | Unsupported msg -> "Unsupported: " ^ msg

and raise_check_error (error: type_error) =
  raise (CheckError error)
