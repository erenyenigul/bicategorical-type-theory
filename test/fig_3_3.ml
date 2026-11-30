open Bicategorical_tt
open Syntax
open Util

(* Figure 3.3: the strict 2-category of types (in context Γ) *)

let suite =
  let gamma = Extend (BaseTy "A", Nil) in
  let delta = Extend (BaseTy "B", gamma) in
  (* Γ | Q ⊢ r : R,  Γ | R ⊢ s, s', s'' : S,  Γ | S ⊢ t, ... : T,  Γ | T ⊢ u : U *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type gamma);
      ("Q", Type gamma);
      ("R", Type gamma);
      ("S", Type gamma);
      ("T", Type gamma);
      ("U", Type gamma);
      ("r", Term (gamma, BaseTy "Q", BaseTy "R"));
      ("s", Term (gamma, BaseTy "R", BaseTy "S"));
      ("s'", Term (gamma, BaseTy "R", BaseTy "S"));
      ("s''", Term (gamma, BaseTy "R", BaseTy "S"));
      ("t", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t'", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t''", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t'''", Term (gamma, BaseTy "S", BaseTy "T"));
      ("u", Term (gamma, BaseTy "T", BaseTy "U"));
      ("sigma", TermReduction (Var "s", Var "s'"));
      ("sigma'", TermReduction (Var "s'", Var "s''"));
      ("rho", TermReduction (Var "t", Var "t'"));
      ("rho'", TermReduction (Var "t'", Var "t''"));
      ("tau", TermReduction (Var "t''", Var "t'''"));
    ]
  in
  {
    title = "Figure 3.3: strict 2-category of types";
    signature = sgn;
    tests =
    [
      accept "identity term 1_T" (Term (Id (gamma, BaseTy "T")));
      accept "composition st : T" (Term (Compose (Var "s", Var "t")));
      accept "left unit 1_S t ≡ t" (TermEquality (Compose (Id (gamma, BaseTy "S"), Var "t"), Var "t"));
      accept "right unit t 1_T ≡ t" (TermEquality (Compose (Var "t", Id (gamma, BaseTy "T")), Var "t"));
      accept "associativity r(st) ≡ (rs)t"
        (TermEquality (Compose (Var "r", Compose (Var "s", Var "t")), Compose (Compose (Var "r", Var "s"), Var "t")));
      accept "identity reduction 1_t : t ⇝ t" (TermReduction (Id (Var "t")));
      accept "vertical composition ρ • ρ'" (TermReduction (Compose (Var "rho", Var "rho'")));
      accept "left whisker s ◁ ρ" (TermReduction (LeftWhisker (Var "s", Var "rho")));
      accept "right whisker σ ▷ t" (TermReduction (RightWhisker (Var "sigma", Var "t")));
      accept "vertical left unit 1_t • ρ ≡ ρ" (TermReductionEquality (Compose (Id (Var "t"), Var "rho"), Var "rho"));
      accept "vertical right unit ρ • 1_t' ≡ ρ" (TermReductionEquality (Compose (Var "rho", Id (Var "t'")), Var "rho"));
      accept "vertical associativity (ρ • ρ') • τ ≡ ρ • (ρ' • τ)"
        (TermReductionEquality
           (Compose (Compose (Var "rho", Var "rho'"), Var "tau"), Compose (Var "rho", Compose (Var "rho'", Var "tau"))));
      accept "1_s ▷ t ≡ 1_{st}"
        (TermReductionEquality (RightWhisker (Id (Var "s"), Var "t"), Id (Compose (Var "s", Var "t"))));
      accept "s ◁ 1_t ≡ 1_{st}"
        (TermReductionEquality (LeftWhisker (Var "s", Id (Var "t")), Id (Compose (Var "s", Var "t"))));
      accept "(s ◁ ρ) • (s ◁ ρ') ≡ s ◁ (ρ • ρ')"
        (TermReductionEquality
           (Compose (LeftWhisker (Var "s", Var "rho"), LeftWhisker (Var "s", Var "rho'")), LeftWhisker (Var "s", Compose (Var "rho", Var "rho'"))));
      accept "(σ ▷ t) • (σ' ▷ t) ≡ (σ • σ') ▷ t"
        (TermReductionEquality
           ( Compose (RightWhisker (Var "sigma", Var "t"), RightWhisker (Var "sigma'", Var "t")),
             RightWhisker (Compose (Var "sigma", Var "sigma'"), Var "t") ));
      accept "interchange (σ ▷ t) • (s' ◁ ρ) ≡ (s ◁ ρ) • (σ ▷ t')"
        (TermReductionEquality
           ( Compose (RightWhisker (Var "sigma", Var "t"), LeftWhisker (Var "s'", Var "rho")),
             Compose (LeftWhisker (Var "s", Var "rho"), RightWhisker (Var "sigma", Var "t'")) ));
      accept "1_S ◁ ρ ≡ ρ" (TermReductionEquality (LeftWhisker (Id (gamma, BaseTy "S"), Var "rho"), Var "rho"));
      accept "ρ ▷ 1_T ≡ ρ" (TermReductionEquality (RightWhisker (Var "rho", Id (gamma, BaseTy "T")), Var "rho"));
      accept "r ◁ (s ◁ ρ) ≡ rs ◁ ρ"
        (TermReductionEquality
           (LeftWhisker (Var "r", LeftWhisker (Var "s", Var "rho")), LeftWhisker (Compose (Var "r", Var "s"), Var "rho")));
      accept "r ◁ (σ ▷ t) ≡ (r ◁ σ) ▷ t"
        (TermReductionEquality
           (LeftWhisker (Var "r", RightWhisker (Var "sigma", Var "t")), RightWhisker (LeftWhisker (Var "r", Var "sigma"), Var "t")));
      accept "(σ ▷ t) ▷ u ≡ σ ▷ tu"
        (TermReductionEquality
           (RightWhisker (RightWhisker (Var "sigma", Var "t"), Var "u"), RightWhisker (Var "sigma", Compose (Var "t", Var "u"))));
      (* negative *)
      reject "composition with mismatched types ts" (Term (Compose (Var "t", Var "s")));
      reject_entry "term in type from another context" "x" Signature.(Term (delta, BaseTy "S", BaseTy "T"));
      reject "distinct term variables t ≢ t'" (TermEquality (Var "t", Var "t'"));
      reject "vertical composition with mismatched boundary ρ • ρ"
        (TermReduction (Compose (Var "rho", Var "rho")));
      reject "left whisker with mismatched boundary t ◁ σ" (TermReduction (LeftWhisker (Var "t", Var "sigma")));
      reject "right whisker with mismatched boundary ρ ▷ s" (TermReduction (RightWhisker (Var "rho", Var "s")));
      reject_entry "reduction between non-parallel terms" "bad" Signature.(TermReduction (Var "s", Var "t"));
    ];
  }
