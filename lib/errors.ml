type type_error =
  | ContextMismatch of { location : string option }
  | SubstitutionMismatch of { location : string option }
  | SubstitutionReductionMismatch of { location : string option }
  | TermMismatch of { location : string option }
  | TermReductionMismatch of { location : string option }
  | UnboundName of string                 (* name not declared in the signature *)
  | WrongSort of { name : string; expected : string; found : string }
  | DuplicateDeclaration of string        (* name declared twice in the signature *)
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
  | TermMismatch { location } -> "Term mismatch" ^ at location
  | TermReductionMismatch { location } -> "Term reduction mismatch" ^ at location
  | UnboundName name -> "Unbound name " ^ name
  | WrongSort { name; expected; found } ->
      Printf.sprintf "%s is declared as a %s, but used as a %s" name found expected
  | DuplicateDeclaration name -> "Duplicate declaration of " ^ name
  | Unsupported msg -> "Unsupported: " ^ msg
