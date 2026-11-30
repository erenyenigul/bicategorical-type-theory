open Bicategorical_tt
open Syntax

let ctx1 = Extend (BaseTy "A", Nil)
let ctx2 = Extend (BaseTy "B", ctx1)

let sub1 : substitution = Var "x"
let sub2 : substitution = Var "y"
let sub_red1 : substitution_reduction = Var "rho"

(* Declarations, in dependency order. *)
let declarations : (string * Signature.entry) list = [
  ("A", Type Nil);
  ("B", Type ctx1);
  ("x", Substitution (ctx1, ctx2));
  ("y", Substitution (ctx1, ctx2));
  ("rho", SubstitutionReduction (sub1, sub2));
]

let () =
  match Check.check declarations (SubstitutionReductionEquality (sub_red1, sub_red1)) with
  | Success -> print_endline "Substitution reduction check passed."
  | Failure err ->
      print_endline ("Substitution reduction check failed: " ^ Errors.string_of_type_error err)
