open Bicategorical_tt
open Syntax
open Util

(* Figure 3.2: the strict 2-category of contexts *)

let suite =
  let gamma = Extend (BaseTy "A", Nil) in
  let delta = Extend (BaseTy "B", gamma) in
  let theta = Extend (BaseTy "C", Nil) in
  (* Z ⊢ r : Θ,  Θ ⊢ s, s', s'' : Δ,  Δ ⊢ t, t', t'', t''' : Γ *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type gamma);
      ("C", Type Nil);
      ("r", Substitution (Nil, theta));
      ("r'", Substitution (Nil, theta));
      ("s", Substitution (theta, delta));
      ("s'", Substitution (theta, delta));
      ("s''", Substitution (theta, delta));
      ("t", Substitution (delta, gamma));
      ("t'", Substitution (delta, gamma));
      ("t''", Substitution (delta, gamma));
      ("t'''", Substitution (delta, gamma));
      ("kappa", SubstitutionReduction (Var "r", Var "r'"));
      ("sigma", SubstitutionReduction (Var "s", Var "s'"));
      ("sigma'", SubstitutionReduction (Var "s'", Var "s''"));
      ("rho", SubstitutionReduction (Var "t", Var "t'"));
      ("rho'", SubstitutionReduction (Var "t'", Var "t''"));
      ("tau", SubstitutionReduction (Var "t''", Var "t'''"));
    ]
  in
  {
    title = "Figure 3.2: strict 2-category of contexts";
    signature = sgn;
    tests =
    [
      accept "identity substitution 1_Γ : Γ" (Substitution (Id gamma));
      accept "composition st : Γ" (Substitution (Compose (Var "s", Var "t")));
      accept "left unit 1_Δ s ≡ s" (SubstitutionEquality (Compose (Id theta, Var "s"), Var "s"));
      accept "right unit s 1_Γ ≡ s" (SubstitutionEquality (Compose (Var "s", Id delta), Var "s"));
      accept "associativity r(st) ≡ (rs)t"
        (SubstitutionEquality (Compose (Var "r", Compose (Var "s", Var "t")), Compose (Compose (Var "r", Var "s"), Var "t")));
      accept "identity reduction 1_s : s ⇝ s" (SubstitutionReduction (Id (Var "s")));
      accept "vertical composition ρ • ρ'" (SubstitutionReduction (Compose (Var "rho", Var "rho'")));
      accept "left whisker s ◁ ρ" (SubstitutionReduction (LeftWhisker (Var "s", Var "rho")));
      accept "right whisker σ ▷ t" (SubstitutionReduction (RightWhisker (Var "sigma", Var "t")));
      accept "vertical left unit 1_t • ρ ≡ ρ"
        (SubstitutionReductionEquality (Compose (Id (Var "t"), Var "rho"), Var "rho"));
      accept "vertical right unit ρ • 1_t' ≡ ρ"
        (SubstitutionReductionEquality (Compose (Var "rho", Id (Var "t'")), Var "rho"));
      accept "vertical associativity (ρ • ρ') • τ ≡ ρ • (ρ' • τ)"
        (SubstitutionReductionEquality
           (Compose (Compose (Var "rho", Var "rho'"), Var "tau"), Compose (Var "rho", Compose (Var "rho'", Var "tau"))));
      accept "1_s ▷ t ≡ 1_{st}"
        (SubstitutionReductionEquality (RightWhisker (Id (Var "s"), Var "t"), Id (Compose (Var "s", Var "t"))));
      accept "s ◁ 1_t ≡ 1_{st}"
        (SubstitutionReductionEquality (LeftWhisker (Var "s", Id (Var "t")), Id (Compose (Var "s", Var "t"))));
      accept "(s ◁ ρ) • (s ◁ ρ') ≡ s ◁ (ρ • ρ')"
        (SubstitutionReductionEquality
           (Compose (LeftWhisker (Var "s", Var "rho"), LeftWhisker (Var "s", Var "rho'")), LeftWhisker (Var "s", Compose (Var "rho", Var "rho'"))));
      accept "(σ ▷ t) • (σ' ▷ t) ≡ (σ • σ') ▷ t"
        (SubstitutionReductionEquality
           ( Compose (RightWhisker (Var "sigma", Var "t"), RightWhisker (Var "sigma'", Var "t")),
             RightWhisker (Compose (Var "sigma", Var "sigma'"), Var "t") ));
      accept "interchange (σ ▷ t) • (s' ◁ ρ) ≡ (s ◁ ρ) • (σ ▷ t')"
        (SubstitutionReductionEquality
           ( Compose (RightWhisker (Var "sigma", Var "t"), LeftWhisker (Var "s'", Var "rho")),
             Compose (LeftWhisker (Var "s", Var "rho"), RightWhisker (Var "sigma", Var "t'")) ));
      accept "1_Δ ◁ ρ ≡ ρ" (SubstitutionReductionEquality (LeftWhisker (Id delta, Var "rho"), Var "rho"));
      accept "ρ ▷ 1_Γ ≡ ρ" (SubstitutionReductionEquality (RightWhisker (Var "rho", Id gamma), Var "rho"));
      accept "r ◁ (s ◁ ρ) ≡ rs ◁ ρ"
        (SubstitutionReductionEquality
           (LeftWhisker (Var "r", LeftWhisker (Var "s", Var "rho")), LeftWhisker (Compose (Var "r", Var "s"), Var "rho")));
      accept "r ◁ (σ ▷ t) ≡ (r ◁ σ) ▷ t"
        (SubstitutionReductionEquality
           (LeftWhisker (Var "r", RightWhisker (Var "sigma", Var "t")), RightWhisker (LeftWhisker (Var "r", Var "sigma"), Var "t")));
      accept "(κ ▷ s) ▷ t ≡ κ ▷ st"
        (SubstitutionReductionEquality
           (RightWhisker (RightWhisker (Var "kappa", Var "s"), Var "t"), RightWhisker (Var "kappa", Compose (Var "s", Var "t"))));
      (* a closed component (scalar α : 1_Θ ⇝ 1_Θ) slides past σ by interchange;
         the whole diagram is not boundary-connected, so nothing is normalized *)
      accept "(α ▷ s) • σ ≡ σ • (α ▷ s') (scalar slides)"
        ~extra:Signature.[ ("alpha", SubstitutionReduction (Id theta, Id theta)) ]
        (SubstitutionReductionEquality
           ( Compose (RightWhisker (Var "alpha", Var "s"), Var "sigma"),
             Compose (Var "sigma", RightWhisker (Var "alpha", Var "s'")) ));
      (* negative *)
      reject "composition with mismatched boundary ts" (Substitution (Compose (Var "t", Var "s")));
      reject "distinct substitution variables s ≢ s'" (SubstitutionEquality (Var "s", Var "s'"));
      reject "vertical composition with mismatched boundary ρ • ρ"
        (SubstitutionReduction (Compose (Var "rho", Var "rho")));
      reject "left whisker with mismatched boundary t ◁ σ"
        (SubstitutionReduction (LeftWhisker (Var "t", Var "sigma")));
      reject "right whisker with mismatched boundary ρ ▷ s"
        (SubstitutionReduction (RightWhisker (Var "rho", Var "s")));
      reject_entry "reduction between non-parallel substitutions" "bad"
        Signature.(SubstitutionReduction (Var "s", Var "t"));
      reject "wrong interchange (σ ▷ t) • (s' ◁ ρ) ≢ (s ◁ ρ) • (σ ▷ t)"
        (SubstitutionReductionEquality
           ( Compose (RightWhisker (Var "sigma", Var "t"), LeftWhisker (Var "s'", Var "rho")),
             Compose (LeftWhisker (Var "s", Var "rho"), RightWhisker (Var "sigma", Var "t")) ));
    ];
  }
