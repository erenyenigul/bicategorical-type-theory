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
      (* the decidable fragment: a reduction between longer terms is only a
         problem when some node reads hidden terms (π in its boundary) *)
      accept "reduction between longer terms, nothing reads hidden terms"
        ~extra:Signature.[
          ("S", Type gamma);
          ("f", Term (gamma, BaseTy "S", BaseTy "S"));
          ("g", Term (gamma, BaseTy "S", BaseTy "S"));
          ("fg", TermReduction (Compose (Var "f", Var "g"), Var "f"));
        ]
        (Context Nil);
      reject "reduction between longer terms while μ : π ⇝ π reads hidden terms"
        ~extra:Signature.[
          ("S", Type gamma);
          ("f", Term (gamma, BaseTy "S", BaseTy "S"));
          ("g", Term (gamma, BaseTy "S", BaseTy "S"));
          ("fg", TermReduction (Compose (Var "f", Var "g"), Var "f"));
          ("mu", SubstitutionReduction (Weaken (gamma, BaseTy "S"), Weaken (gamma, BaseTy "S")));
        ]
        (Context Nil);
      accept "reductions between single generators while μ reads hidden terms"
        ~extra:Signature.[
          ("S", Type gamma);
          ("f", Term (gamma, BaseTy "S", BaseTy "S"));
          ("g", Term (gamma, BaseTy "S", BaseTy "S"));
          ("fg", TermReduction (Var "f", Var "g"));
          ("mu", SubstitutionReduction (Weaken (gamma, BaseTy "S"), Weaken (gamma, BaseTy "S")));
        ]
        (Context Nil);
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
