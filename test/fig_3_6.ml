open Bicategorical_tt
open Syntax
open Util

(* Figure 3.6: local substitution (map) *)

let suite =
  let gamma = Extend (BaseTy "A", Nil) in
  let delta = Extend (BaseTy "B", gamma) in
  let theta = Extend (BaseTy "C", Nil) in
  (* Δ ⊢ s, s', s'' : Γ,  ρ : s ⇝ s',  τ : s' ⇝ s'',
     Θ ⊢ a, a' : Δ,  κ : a ⇝ a',
     Γ | S ⊢ t, t' : T,  red : t ⇝ t' *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type gamma);
      ("C", Type Nil);
      ("S", Type gamma);
      ("T", Type gamma);
      ("s", Substitution (delta, gamma));
      ("s'", Substitution (delta, gamma));
      ("s''", Substitution (delta, gamma));
      ("rho", SubstitutionReduction (Var "s", Var "s'"));
      ("tau", SubstitutionReduction (Var "s'", Var "s''"));
      ("a", Substitution (theta, delta));
      ("a'", Substitution (theta, delta));
      ("kappa", SubstitutionReduction (Var "a", Var "a'"));
      ("t", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t'", Term (gamma, BaseTy "S", BaseTy "T"));
      ("red", TermReduction (Var "t", Var "t'"));
    ]
  in
  (* the two sides of rew-tm *)
  let rew_lhs : term = Compose (SubTm (Var "t", Var "s"), Map (BaseTy "T", Var "rho")) in
  let rew_rhs : term = Compose (Map (BaseTy "S", Var "rho"), SubTm (Var "t", Var "s'")) in
  {
    title = "Figure 3.6: local substitution";
    signature = sgn;
    tests =
    [
      accept "map: map T ρ : T[s] → T[s']" (Term (Map (BaseTy "T", Var "rho")));
      accept "rew-tm: t[s](map T ρ) ≡ (map S ρ)t[s']" (TermEquality (rew_lhs, rew_rhs));
      accept "rew-red: red[s] ▷ map T ρ ≡ map S ρ ◁ red[s']"
        (TermReductionEquality
           ( RightWhisker (SubRed (Var "red", Var "s"), Map (BaseTy "T", Var "rho")),
             LeftWhisker (Map (BaseTy "S", Var "rho"), SubRed (Var "red", Var "s'")) ));
      (* map-comp on the source word of a diagram: two map wires that no node
         touches are one wire. Whiskering (concat) and rew-red (slide) put
         maps next to each other without merging them. *)
      accept "map S ρ ◁ (map S τ ◁ red[s'']) ≡ (map S ρ · map S τ) ◁ red[s'']"
        (TermReductionEquality
           ( LeftWhisker (Map (BaseTy "S", Var "rho"), LeftWhisker (Map (BaseTy "S", Var "tau"), SubRed (Var "red", Var "s''"))),
             LeftWhisker (Compose (Map (BaseTy "S", Var "rho"), Map (BaseTy "S", Var "tau")), SubRed (Var "red", Var "s''")) ));
      accept "map S ρ ◁ (red[s'] ▷ map T τ) ≡ (map S ρ · map S τ) ◁ red[s'']"
        (TermReductionEquality
           ( LeftWhisker (Map (BaseTy "S", Var "rho"), RightWhisker (SubRed (Var "red", Var "s'"), Map (BaseTy "T", Var "tau"))),
             LeftWhisker (Compose (Map (BaseTy "S", Var "rho"), Map (BaseTy "S", Var "tau")), SubRed (Var "red", Var "s''")) ));
      (* vertical composition across a cut where the words differ by map-comp:
         ∂⁺ of the first is map S ρ · map S τ · t'[s''] (two wires), ∂⁻ of the
         second is map S (ρ • τ) · t'[s''] (one wire), so the second's slices
         must be realigned before they are appended. Both sides keep the maps
         unmerged in the source, so only the alignment is tested. *)
      accept "(map S ρ ◁ map S τ ◁ red[s'']) • ((map S ρ · map S τ) ◁ red2[s'']) ≡ map S ρ ◁ map S τ ◁ (red • red2)[s'']"
        ~extra:Signature.[ ("t''", Term (gamma, BaseTy "S", BaseTy "T")); ("red2", TermReduction (Var "t'", Var "t''")) ]
        (TermReductionEquality
           ( Compose
               ( LeftWhisker (Map (BaseTy "S", Var "rho"), LeftWhisker (Map (BaseTy "S", Var "tau"), SubRed (Var "red", Var "s''"))),
                 LeftWhisker (Compose (Map (BaseTy "S", Var "rho"), Map (BaseTy "S", Var "tau")), SubRed (Var "red2", Var "s''")) ),
             LeftWhisker
               ( Map (BaseTy "S", Var "rho"),
                 LeftWhisker (Map (BaseTy "S", Var "tau"), SubRed (Compose (Var "red", Var "red2"), Var "s''")) ) ));
      accept "map-id: map T 1_s ≡ 1_{T[s]}"
        (TermEquality (Map (BaseTy "T", Id (Var "s")), Id (delta, SubTy (BaseTy "T", Var "s"))));
      accept "map-comp: map T (ρ • τ) ≡ (map T ρ)(map T τ)"
        (TermEquality (Map (BaseTy "T", Compose (Var "rho", Var "tau")), Compose (Map (BaseTy "T", Var "rho"), Map (BaseTy "T", Var "tau"))));
      accept "map-lwhisker: map T (a ◁ ρ) ≡ (map T ρ)[a]"
        (TermEquality (Map (BaseTy "T", LeftWhisker (Var "a", Var "rho")), SubTm (Map (BaseTy "T", Var "rho"), Var "a")));
      accept "map-rwhisker: map T (κ ▷ s) ≡ map (T[s]) κ"
        (TermEquality (Map (BaseTy "T", RightWhisker (Var "kappa", Var "s")), Map (SubTy (BaseTy "T", Var "s"), Var "kappa")));
      (* map-rwhisker + extend-con-Red: map X[π] (Γ.ρ) ≡ map X (Γ.ρ ▷ π) ≡ map X 1 *)
      accept "map X[π_T] (Γ.ρ) ≡ 1"
        ~extra:Signature.[ ("X", Type gamma) ]
        (let pi_t = Weaken (gamma, BaseTy "T") in
         TermEquality
           ( Map (SubTy (BaseTy "X", pi_t), ExtendConRed (Var "red")),
             Id (Extend (BaseTy "S", gamma), SubTy (BaseTy "X", Compose (ExtendConTm (Var "t"), pi_t))) ));
      (* rew-tm is a 1-cell equation, so boundaries must be compared modulo it *)
      accept "γ • δ with ∂⁺γ = t[s](map T ρ) and ∂⁻δ = (map S ρ)t[s']"
        ~extra:
          Signature.
            [ ("gamma", TermReduction (rew_lhs, rew_lhs)); ("delta", TermReduction (rew_rhs, rew_rhs)) ]
        (TermReduction (Compose (Var "gamma", Var "delta")));
      (* critical pair fuse (map-comp) vs push (rew-tm) on t[s] · map T ρ · map T τ *)
      accept "t[s] · map T ρ · map T τ ≡ map S ρ · t[s'] · map T τ"
        (TermEquality (Compose (rew_lhs, Map (BaseTy "T", Var "tau")), Compose (rew_rhs, Map (BaseTy "T", Var "tau"))));
      (* negative *)
      reject "map with a type from the wrong context"
        ~extra:Signature.[ ("X", Type delta) ]
        (Term (Map (BaseTy "X", Var "rho")));
      reject "map T ρ ≢ map T τ" (TermEquality (Map (BaseTy "T", Var "rho"), Map (BaseTy "T", Var "tau")));
    ];
  }
