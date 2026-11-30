open Bicategorical_tt
open Syntax
open Util

(* Figure 3.5: global substitution *)

let suite =
  let gamma = Extend (BaseTy "A", Nil) in
  let delta = Extend (BaseTy "B", gamma) in
  let theta = Extend (BaseTy "C", Nil) in
  (* Δ ⊢ s, s' : Γ,  Θ ⊢ s₀ : Δ *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type gamma);
      ("C", Type Nil);
      ("R", Type gamma);
      ("S", Type gamma);
      ("T", Type gamma);
      ("s", Substitution (delta, gamma));
      ("s'", Substitution (delta, gamma));
      ("s0", Substitution (theta, delta));
      ("r", Term (gamma, BaseTy "R", BaseTy "S"));
      ("r'", Term (gamma, BaseTy "R", BaseTy "S"));
      ("t", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t'", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t''", Term (gamma, BaseTy "S", BaseTy "T"));
      ("sigma", TermReduction (Var "r", Var "r'"));
      ("rho", TermReduction (Var "t", Var "t'"));
      ("rho'", TermReduction (Var "t'", Var "t''"));
    ]
  in
  {
    title = "Figure 3.5: global substitution";
    signature = sgn;
    tests =
    [
      accept "sub-ty: Δ ⊢ T[s] type" (Type (delta, SubTy (BaseTy "T", Var "s")));
      accept "sub-tm: t[s] : T[s]" (Term (SubTm (Var "t", Var "s")));
      accept "sub-red: ρ[s] : t[s] ⇝ t'[s]" (TermReduction (SubRed (Var "rho", Var "s")));
      accept "sub-pres-id: 1_T[s] ≡ 1_{T[s]}"
        (TermEquality (SubTm (Id (gamma, BaseTy "T"), Var "s"), Id (delta, SubTy (BaseTy "T", Var "s"))));
      accept "sub-pres-comp: (rt)[s] ≡ r[s]t[s]"
        (TermEquality (SubTm (Compose (Var "r", Var "t"), Var "s"), Compose (SubTm (Var "r", Var "s"), SubTm (Var "t", Var "s"))));
      accept "sub-red-pres-id: 1_t[s] ≡ 1_{t[s]}"
        (TermReductionEquality (SubRed (Id (Var "t"), Var "s"), Id (SubTm (Var "t", Var "s"))));
      accept "sub-red-pres-comp: (ρ • ρ')[s] ≡ ρ[s] • ρ'[s]"
        (TermReductionEquality
           (SubRed (Compose (Var "rho", Var "rho'"), Var "s"), Compose (SubRed (Var "rho", Var "s"), SubRed (Var "rho'", Var "s"))));
      accept "sub-pres-lwhisker: (r ◁ ρ)[s] ≡ r[s] ◁ ρ[s]"
        (TermReductionEquality
           (SubRed (LeftWhisker (Var "r", Var "rho"), Var "s"), LeftWhisker (SubTm (Var "r", Var "s"), SubRed (Var "rho", Var "s"))));
      accept "sub-pres-rwhisker: (σ ▷ t)[s] ≡ σ[s] ▷ t[s]"
        (TermReductionEquality
           (SubRed (RightWhisker (Var "sigma", Var "t"), Var "s"), RightWhisker (SubRed (Var "sigma", Var "s"), SubTm (Var "t", Var "s"))));
      accept "sub-id: T[1_Γ] ≡ T" (TypeEquality (gamma, SubTy (BaseTy "T", Id gamma), BaseTy "T"));
      accept "sub-id: t[1_Γ] ≡ t" (TermEquality (SubTm (Var "t", Id gamma), Var "t"));
      accept "sub-id: ρ[1_Γ] ≡ ρ" (TermReductionEquality (SubRed (Var "rho", Id gamma), Var "rho"));
      accept "sub-comp: T[s][s₀] ≡ T[s₀s]"
        (TypeEquality (theta, SubTy (SubTy (BaseTy "T", Var "s"), Var "s0"), SubTy (BaseTy "T", Compose (Var "s0", Var "s"))));
      accept "sub-comp: t[s][s₀] ≡ t[s₀s]"
        (TermEquality (SubTm (SubTm (Var "t", Var "s"), Var "s0"), SubTm (Var "t", Compose (Var "s0", Var "s"))));
      accept "sub-comp: ρ[s][s₀] ≡ ρ[s₀s]"
        (TermReductionEquality (SubRed (SubRed (Var "rho", Var "s"), Var "s0"), SubRed (Var "rho", Compose (Var "s0", Var "s"))));
      (* negative *)
      reject "T[s] is not a type in Γ" (Type (gamma, SubTy (BaseTy "T", Var "s")));
      reject "t[s] with substitution into the wrong context" (Term (SubTm (Var "t", Var "s0")));
      reject "T[s][s₀] ≢ T[s]"
        (TypeEquality (theta, SubTy (SubTy (BaseTy "T", Var "s"), Var "s0"), SubTy (BaseTy "T", Var "s")));
      reject "T[s] ≢ T[s'] for distinct s, s'"
        (TypeEquality (delta, SubTy (BaseTy "T", Var "s"), SubTy (BaseTy "T", Var "s'")));
      reject "composition across T[s] and T[s'] fg"
        ~extra:
          Signature.
            [
              ("f", Term (delta, SubTy (BaseTy "T", Var "s"), SubTy (BaseTy "T", Var "s")));
              ("g", Term (delta, SubTy (BaseTy "T", Var "s'"), SubTy (BaseTy "T", Var "s'")));
            ]
        (Term (Compose (Var "f", Var "g")));
      reject "X declared in Δ ≢ Y declared in Γ, weakened to Δ"
        ~extra:Signature.[ ("X", Type delta); ("Y", Type gamma) ]
        (TypeEquality (delta, BaseTy "X", SubTy (BaseTy "Y", Weaken (gamma, BaseTy "B"))));
    ];
  }
