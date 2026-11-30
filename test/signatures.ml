open Bicategorical_tt
open Syntax
open Util

(* Name resolution against the signature *)

let suite =
  let gamma = Extend (BaseTy "A", Nil) in
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("s", Substitution (gamma, gamma));
      ("rho", SubstitutionReduction (Var "s", Var "s"));
    ]
  in
  {
    title = "Signatures";
    signature = sgn;
    tests =
    [
      accept "declared substitution s : Γ" (Substitution (Var "s"));
      accept "declared reduction ρ : s ⇝ s" (SubstitutionReduction (Var "rho"));
      reject "unbound name" (Substitution (Var "nope"));
      reject "unbound type" (Context (Extend (BaseTy "Nope", Nil)));
      reject "name used at the wrong sort (ρ as a substitution)" (Substitution (Var "rho"));
      reject "name used at the wrong sort (s as a term)" (Term (Var "s"));
      reject_entry "duplicate declaration of s" "s" Signature.(Substitution (gamma, gamma));
      reject_entry "duplicate name across sorts" "rho" Signature.(Type Nil);
      reject_entry "declaration mentions an undeclared type" "x"
        Signature.(Term (gamma, BaseTy "Nope", BaseTy "A"));
      reject "declaration mentions a later one"
        ~extra:
          Signature.
            [
              ("k", SubstitutionReduction (Var "z", Var "z"));
              ("z", Substitution (gamma, gamma));
            ]
        (Context Nil);
    ];
  }
