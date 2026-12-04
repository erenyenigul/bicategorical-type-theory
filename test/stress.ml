open Bicategorical_tt
open Syntax
open Util

(* Stress tests: each equality needs several rules of Figs 3.2–3.6 at once.
   Strict, split BTT: the invertible 2-cells of Figs 3.4–3.6 (comm, sub-on-id,
   sub-on-comp, map t ρ, map-id, map-comp, map-lwhisker, map-rwhisker, …) are
   identities, so their source and target are equal.

   Composition is diagrammatic everywhere: [Compose (a, b)] is "a then b". *)

let tm x : term = Var x
let tr x : term_reduction = Var x
let sb x : substitution = Var x
let sr x : substitution_reduction = Var x
let ty x : ty = BaseTy x

(* ------------------------------------------------------------------ *)
(* 1. Maps, rew-tm / rew-red, and multi-wire term reductions           *)
(* ------------------------------------------------------------------ *)

let maps =
  let gamma = Extend (ty "A", Nil) in
  let delta = Extend (ty "B", gamma) in
  let theta = Extend (ty "C", Nil) in
  (* Δ ⊢ s, s', s'' : Γ,  ρ, ρ₂ : s ⇝ s',  τ : s' ⇝ s'',
     Θ ⊢ a, a' : Δ,  κa : a ⇝ a',
     Γ | S ⊢ f, f' : T,  Γ | T ⊢ g, g' : U,  Γ | S ⊢ h : U,
     α : f ⇝ f',  β : g ⇝ g',  e, e₂ : f ⇝ f,
     μ : fg ⇝ h (2 → 1),  ν : h ⇝ fg (1 → 2),  δ : fg ⇝ f'g' (2 → 2),
     Δ | S[s] ⊢ k : T[s'],  κ : k ⇝ f[s]·map T ρ,  κ₂ : f'[s]·map T ρ ⇝ k *)
  let f_s = SubTm (tm "f", sb "s") in
  let f'_s = SubTm (tm "f'", sb "s") in
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type gamma);
      ("C", Type Nil);
      ("S", Type gamma);
      ("T", Type gamma);
      ("U", Type gamma);
      ("s", Substitution (delta, gamma));
      ("s'", Substitution (delta, gamma));
      ("s''", Substitution (delta, gamma));
      ("rho", SubstitutionReduction (sb "s", sb "s'"));
      ("rho2", SubstitutionReduction (sb "s", sb "s'"));
      ("tau", SubstitutionReduction (sb "s'", sb "s''"));
      ("a", Substitution (theta, delta));
      ("a'", Substitution (theta, delta));
      ("kappa_a", SubstitutionReduction (sb "a", sb "a'"));
      ("f", Term (gamma, ty "S", ty "T"));
      ("f'", Term (gamma, ty "S", ty "T"));
      ("g", Term (gamma, ty "T", ty "U"));
      ("g'", Term (gamma, ty "T", ty "U"));
      ("h", Term (gamma, ty "S", ty "U"));
      ("alpha", TermReduction (tm "f", tm "f'"));
      ("beta", TermReduction (tm "g", tm "g'"));
      ("e", TermReduction (tm "f", tm "f"));
      ("e2", TermReduction (tm "f", tm "f"));
      ("mu", TermReduction (Compose (tm "f", tm "g"), tm "h"));
      ("nu", TermReduction (tm "h", Compose (tm "f", tm "g")));
      ("delta", TermReduction (Compose (tm "f", tm "g"), Compose (tm "f'", tm "g'")));
      ("k", Term (delta, SubTy (ty "S", sb "s"), SubTy (ty "T", sb "s'")));
      ("kappa", TermReduction (tm "k", Compose (f_s, Map (ty "T", sr "rho"))));
      ("kappa2", TermReduction (Compose (f'_s, Map (ty "T", sr "rho")), tm "k"));
    ]
  in
  let map_ x r : term = Map (ty x, r) in
  let red_s r x : term_reduction = SubRed (r, sb x) in
  let rho = sr "rho" and tau = sr "tau" in
  let alpha_g : term_reduction = RightWhisker (tr "alpha", tm "g") in
  let f'_beta : term_reduction = LeftWhisker (tm "f'", tr "beta") in
  let f_beta : term_reduction = LeftWhisker (tm "f", tr "beta") in
  let alpha_g' : term_reduction = RightWhisker (tr "alpha", tm "g'") in
  {
    title = "Stress 1: maps, rew-red and multi-wire term reductions";
    signature = sgn;
    tests =
      [
        (* sub-pres-rwhisker; rew-red with τ := α ▷ g (rew-red holds for any
           reduction, whiskered ones included); the map passes g[s] (no node)
           and then the block {α} on f[s]. *)
        accept "(α ▷ g)[s] ▷ map U ρ ≡ map S ρ ◁ (α ▷ g)[s']"
          (TermReductionEquality
             (RightWhisker (red_s alpha_g "s", map_ "U" rho), LeftWhisker (map_ "S" rho, red_s alpha_g "s'")));
        (* sub-red-pres-comp, sub-pres-(l|r)whisker; interchange in Γ
           ((α ▷ g) • (f' ◁ β) ≡ (f ◁ β) • (α ▷ g')); rew-red with that τ. *)
        accept "((α ▷ g) • (f' ◁ β))[s] ▷ map U ρ ≡ map S ρ ◁ ((f ◁ β) • (α ▷ g'))[s']"
          (TermReductionEquality
             ( RightWhisker (red_s (Compose (alpha_g, f'_beta)) "s", map_ "U" rho),
               LeftWhisker (map_ "S" rho, red_s (Compose (f_beta, alpha_g')) "s'") ));
        (* rew-red with τ := ν, a 1 → 2 node: its block widens below it. *)
        accept "ν[s] ▷ map U ρ ≡ map S ρ ◁ ν[s'] (1 → 2 node)"
          (TermReductionEquality
             (RightWhisker (red_s (tr "nu") "s", map_ "U" rho), LeftWhisker (map_ "S" rho, red_s (tr "nu") "s'")));
        (* rew-red with τ := ν • μ : h ⇝ h; μ takes both wires that ν made. *)
        accept "(ν • μ)[s] ▷ map U ρ ≡ map S ρ ◁ (ν • μ)[s'] (2 → 1 node inside the block)"
          (TermReductionEquality
             ( RightWhisker (red_s (Compose (tr "nu", tr "mu")) "s", map_ "U" rho),
               LeftWhisker (map_ "S" rho, red_s (Compose (tr "nu", tr "mu")) "s'") ));
        (* rew-red with τ := ν • δ, a 2 → 2 node below a 1 → 2 node. *)
        accept "(ν • δ)[s] ▷ map U ρ ≡ map S ρ ◁ (ν • δ)[s']"
          (TermReductionEquality
             ( RightWhisker (red_s (Compose (tr "nu", tr "delta")) "s", map_ "U" rho),
               LeftWhisker (map_ "S" rho, red_s (Compose (tr "nu", tr "delta")) "s'") ));
        (* rew-red with τ := μ, whose domain fg is two wires left of the map. *)
        accept "μ[s] ▷ map U ρ ≡ map S ρ ◁ μ[s'] (2 → 1 node left of the map)"
          (TermReductionEquality
             (RightWhisker (red_s (tr "mu") "s", map_ "U" rho), LeftWhisker (map_ "S" rho, red_s (tr "mu") "s'")));
        (* rew-red twice (ρ, then τ), and associativity of whiskering. The maps
           stay two wires on both sides. *)
        accept "(α[s] ▷ map T ρ) ▷ map T τ ≡ map S ρ ◁ (map S τ ◁ α[s''])"
          (TermReductionEquality
             ( RightWhisker (RightWhisker (red_s (tr "alpha") "s", map_ "T" rho), map_ "T" tau),
               LeftWhisker (map_ "S" rho, LeftWhisker (map_ "S" tau, red_s (tr "alpha") "s''")) ));
        (* map-comp (map T (ρ • τ) ≡ map T ρ · map T τ), then rew-red twice. *)
        accept "α[s] ▷ map T (ρ • τ) ≡ map S ρ ◁ (map S τ ◁ α[s''])"
          (TermReductionEquality
             ( RightWhisker (red_s (tr "alpha") "s", map_ "T" (Compose (rho, tau))),
               LeftWhisker (map_ "S" rho, LeftWhisker (map_ "S" tau, red_s (tr "alpha") "s''")) ));
        (* sub-pres-rwhisker, sub-comp (α[s][a] ≡ α[as]), map-lwhisker
           ((map T ρ)[a] ≡ map T (a ◁ ρ)), rew-red with a ◁ ρ : as ⇝ as'. *)
        accept "(α[s] ▷ map T ρ)[a] ≡ map S (a ◁ ρ) ◁ α[a s']"
          (TermReductionEquality
             ( SubRed (RightWhisker (red_s (tr "alpha") "s", map_ "T" rho), sb "a"),
               LeftWhisker (map_ "S" (LeftWhisker (sb "a", rho)), SubRed (tr "alpha", Compose (sb "a", sb "s'"))) ));
        (* sub-pres-lwhisker, map-lwhisker, sub-comp; rew-red with a ◁ τ on the
           wire f[as'] that sits between two maps. *)
        accept "(map S ρ ◁ α[s'])[a] ▷ map T (a ◁ τ) ≡ map S (a ◁ ρ) ◁ (map S (a ◁ τ) ◁ α[a s''])"
          (TermReductionEquality
             ( RightWhisker
                 (SubRed (LeftWhisker (map_ "S" rho, red_s (tr "alpha") "s'"), sb "a"), map_ "T" (LeftWhisker (sb "a", tau))),
               LeftWhisker
                 ( map_ "S" (LeftWhisker (sb "a", rho)),
                   LeftWhisker (map_ "S" (LeftWhisker (sb "a", tau)), SubRed (tr "alpha", Compose (sb "a", sb "s''"))) ) ));
        (* sub-comp, map-rwhisker (map T[s] κa ≡ map T (κa ▷ s)), rew-red with
           κa ▷ s : as ⇝ a's. *)
        accept "α[s][a] ▷ map T[s] κa ≡ map S[s] κa ◁ α[s][a']"
          (TermReductionEquality
             ( RightWhisker (SubRed (red_s (tr "alpha") "s", sb "a"), Map (SubTy (ty "T", sb "s"), sr "kappa_a")),
               LeftWhisker (Map (SubTy (ty "S", sb "s"), sr "kappa_a"), SubRed (red_s (tr "alpha") "s", sb "a'")) ));
        (* rew-red for e on the first factor gives map S ρ ◁ e[s'], then
           whiskering preserves composition and sub-red-pres-comp. The cut
           between the factors is f[s]·map T ρ above and map S ρ·f[s'] below:
           the same 1-cell by rew-tm. *)
        accept "(e[s] ▷ map T ρ) • (map S ρ ◁ e₂[s']) ≡ map S ρ ◁ (e • e₂)[s']"
          (TermReductionEquality
             ( Compose (RightWhisker (red_s (tr "e") "s", map_ "T" rho), LeftWhisker (map_ "S" rho, red_s (tr "e2") "s'")),
               LeftWhisker (map_ "S" rho, red_s (Compose (tr "e", tr "e2")) "s'") ));
        (* κ ends on f[s]·map T ρ ≡ map S ρ·f[s'] (rew-tm); rew-red on the
           second factor. The map is produced inside κ's boundary. *)
        accept "κ • (α[s] ▷ map T ρ) ≡ κ • (map S ρ ◁ α[s']) (map produced by κ)"
          (TermReductionEquality
             ( Compose (tr "kappa", RightWhisker (red_s (tr "alpha") "s", map_ "T" rho)),
               Compose (tr "kappa", LeftWhisker (map_ "S" rho, red_s (tr "alpha") "s'")) ));
        (* κ₂ starts on f'[s]·map T ρ; rew-red on the first factor. The map is
           consumed by κ₂. *)
        accept "(α[s] ▷ map T ρ) • κ₂ ≡ (map S ρ ◁ α[s']) • κ₂ (map consumed by κ₂)"
          (TermReductionEquality
             ( Compose (RightWhisker (red_s (tr "alpha") "s", map_ "T" rho), tr "kappa2"),
               Compose (LeftWhisker (map_ "S" rho, red_s (tr "alpha") "s'"), tr "kappa2") ));
        (* Fig 3.3: 1_{f'[s]} ▷ map T ρ ≡ 1_{f'[s]·map T ρ}, then unit. The
           cut is the word f'[s]·map T ρ above and κ₂'s source map S ρ·f'[s']
           below: equal by rew-tm. *)
        accept "(1_{f'[s]} ▷ map T ρ) • κ₂ ≡ κ₂ (cut words differ by rew-tm)"
          (TermReductionEquality (Compose (RightWhisker (Id f'_s, map_ "T" rho), tr "kappa2"), tr "kappa2"));
        (* rew-red on the second factor (e[s] ▷ map T ρ ≡ map S ρ ◁ e[s']),
           whiskering preserves composition, sub-red-pres-comp. *)
        accept "(map S ρ ◁ e[s']) • (e[s] ▷ map T ρ) ≡ map S ρ ◁ (e • e)[s']"
          (TermReductionEquality
             ( Compose (LeftWhisker (map_ "S" rho, red_s (tr "e") "s'"), RightWhisker (red_s (tr "e") "s", map_ "T" rho)),
               LeftWhisker (map_ "S" rho, red_s (Compose (tr "e", tr "e")) "s'") ));
        (* rew-tm twice (f[s] past map T ρ, then f[s'] past map T τ), map-comp, and
           sub-pres-comp. *)
        accept "f[s] · map T ρ · map T τ · g[s''] ≡ map S (ρ • τ) · (fg)[s'']"
          (TermEquality
             ( Compose (Compose (Compose (f_s, map_ "T" rho), map_ "T" tau), SubTm (tm "g", sb "s''")),
               Compose (map_ "S" (Compose (rho, tau)), SubTm (Compose (tm "f", tm "g"), sb "s''")) ));
        (* sub-pres-comp, then rew-tm through g[s] and then f[s]. *)
        accept "(fg)[s] · map U ρ ≡ map S ρ · f[s'] · g[s']"
          (TermEquality
             ( Compose (SubTm (Compose (tm "f", tm "g"), sb "s"), map_ "U" rho),
               Compose (Compose (map_ "S" rho, SubTm (tm "f", sb "s'")), SubTm (tm "g", sb "s'")) ));
        (* negative *)
        (* e • e₂ and e₂ • e are both f ⇝ f but nothing identifies them; rew-red
           takes the left side to map S ρ ◁ (e • e₂)[s']. *)
        reject "(e • e₂)[s] ▷ map T ρ ≢ map S ρ ◁ (e₂ • e)[s'] (same wire, no interchange)"
          (TermReductionEquality
             ( RightWhisker (red_s (Compose (tr "e", tr "e2")) "s", map_ "T" rho),
               LeftWhisker (map_ "S" rho, red_s (Compose (tr "e2", tr "e")) "s'") ));
        (* ρ and ρ₂ are parallel but distinct, so map S ρ ≢ map S ρ₂. *)
        reject "α[s] ▷ map T ρ ≢ map S ρ₂ ◁ α[s'] (wrong reduction in the map)"
          (TermReductionEquality
             (RightWhisker (red_s (tr "alpha") "s", map_ "T" rho), LeftWhisker (map_ "S" (sr "rho2"), red_s (tr "alpha") "s'")));
        (* δ has the boundary of (α ▷ g) • (f' ◁ β) but is another generator. *)
        reject "((α ▷ g) • (f' ◁ β))[s] ▷ map U ρ ≢ map S ρ ◁ δ[s']"
          (TermReductionEquality
             ( RightWhisker (red_s (Compose (alpha_g, f'_beta)) "s", map_ "U" rho),
               LeftWhisker (map_ "S" rho, red_s (tr "delta") "s'") ));
        (* ν • μ : h ⇝ h is a composite of two generators, not the identity. *)
        reject "(ν • μ)[s] ≢ 1_{h[s]} (ν is not μ⁻¹)"
          (TermReductionEquality
             (red_s (Compose (tr "nu", tr "mu")) "s", red_s (Id (tm "h")) "s"));
        reject "f[s] · map T ρ ≢ map S ρ₂ · f[s'] (wrong reduction)"
          (TermEquality (Compose (f_s, map_ "T" rho), Compose (map_ "S" (sr "rho2"), SubTm (tm "f", sb "s'"))));
        reject "h[s] · map U ρ ≢ map S ρ · (fg)[s'] (h is not fg)"
          (TermEquality
             (Compose (SubTm (tm "h", sb "s"), map_ "U" rho), Compose (map_ "S" rho, SubTm (Compose (tm "f", tm "g"), sb "s'"))));
      ];
  }

(* ------------------------------------------------------------------ *)
(* 2. Comprehension with multi-wire term reductions (no π in any       *)
(*    declared substitution reduction, so these are allowed)           *)
(* ------------------------------------------------------------------ *)

let comprehension =
  let gamma = Extend (ty "A", Nil) in
  let delta = Extend (ty "B", gamma) in
  let ctx_s = Extend (ty "S", gamma) and ctx_u = Extend (ty "U", gamma) in
  let pi_s = Weaken (gamma, ty "S") and pi_u = Weaken (gamma, ty "U") in
  let ext x : substitution = ExtendConTm (tm x) in
  let ext_r x : substitution_reduction = ExtendConRed (tr x) in
  (* Γ | S ⊢ f, f' : T,  Γ | T ⊢ g, g' : U,  Γ | S ⊢ h : U,  Γ | X ⊢ k : X,
     α, β, μ, μ₂ : fg ⇝ h, ν, δ as in suite 1,
     Γ.U ⊢ z, z' : Γ.U,  λ : z ⇝ z',  Γ.S ⊢ w : Γ.U,  θ, θ₂ : Γ.h ⇝ w,
     Δ ⊢ s, s' : Γ,  ρ : s ⇝ s' *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type gamma);
      ("S", Type gamma);
      ("T", Type gamma);
      ("U", Type gamma);
      ("X", Type gamma);
      ("f", Term (gamma, ty "S", ty "T"));
      ("f'", Term (gamma, ty "S", ty "T"));
      ("g", Term (gamma, ty "T", ty "U"));
      ("g'", Term (gamma, ty "T", ty "U"));
      ("h", Term (gamma, ty "S", ty "U"));
      ("k", Term (gamma, ty "X", ty "X"));
      ("alpha", TermReduction (tm "f", tm "f'"));
      ("beta", TermReduction (tm "g", tm "g'"));
      ("mu", TermReduction (Compose (tm "f", tm "g"), tm "h"));
      ("mu2", TermReduction (Compose (tm "f", tm "g"), tm "h"));
      ("nu", TermReduction (tm "h", Compose (tm "f", tm "g")));
      ("delta", TermReduction (Compose (tm "f", tm "g"), Compose (tm "f'", tm "g'")));
      ("z", Substitution (ctx_u, ctx_u));
      ("z'", Substitution (ctx_u, ctx_u));
      ("lambda", SubstitutionReduction (sb "z", sb "z'"));
      ("w", Substitution (ctx_s, ctx_u));
      ("theta", SubstitutionReduction (ext "h", sb "w"));
      ("theta2", SubstitutionReduction (ext "h", sb "w"));
      ("s", Substitution (delta, gamma));
      ("s'", Substitution (delta, gamma));
      ("rho", SubstitutionReduction (sb "s", sb "s'"));
    ]
  in
  let ext_fg : substitution = Compose (ext "f", ext "g") in
  let mu_pi : substitution_reduction = RightWhisker (ext_r "mu", pi_u) in
  let f_s = SubTm (tm "f", sb "s") in
  let alpha_s : term_reduction = SubRed (tr "alpha", sb "s") in
  let alpha_s' : term_reduction = SubRed (tr "alpha", sb "s'") in
  let map_ x r : term = Map (ty x, r) in
  {
    title = "Stress 2: comprehension with multi-wire term reductions";
    signature = sgn;
    tests =
      [
        (* extend-con-comp: Γ.(fg) ≡ Γ.f Γ.g (two extension wires);
           extend-con-Red for μ : fg ⇝ h. *)
        accept "Γ.μ ▷ π_U ≡ 1_{π_S} (2 → 1 node in a seam)" (SubstitutionReductionEquality (mu_pi, Id pi_s));
        (* whiskering preserves composition (Fig 3.2), extend-con-Red for ν
           and for δ. *)
        accept "(Γ.ν • Γ.δ) ▷ π_U ≡ 1_{π_S}"
          (SubstitutionReductionEquality (RightWhisker (Compose (ext_r "nu", ext_r "delta"), pi_u), Id pi_s));
        (* extend-con-Red, then unit. The cut is a seam above (Γ.f Γ.g π_U →
           Γ.h π_U after absorbing) and Γ.h π_U below. *)
        accept "(Γ.μ ▷ π_U) • (θ ▷ π_U) ≡ θ ▷ π_U"
          (SubstitutionReductionEquality (Compose (mu_pi, RightWhisker (sr "theta", pi_u)), RightWhisker (sr "theta", pi_u)));
        (* Γ.(f ◁ β) ≡ Γ.f ◁ Γ.β, extend-con-Red, unit; a seam on both sides of
           a cut. *)
        accept "(Γ.μ ▷ π_U) • ((Γ.ν • (Γ.f ◁ Γ.β)) ▷ π_U) ≡ 1_{π_S}"
          (SubstitutionReductionEquality
             ( Compose (mu_pi, RightWhisker (Compose (ext_r "nu", LeftWhisker (ext "f", ext_r "beta")), pi_u)),
               Id pi_s ));
        (* extend-con-Red on the whiskers (Γ.(α ▷ g) ≡ Γ.α ▷ Γ.g, Γ.(f' ◁ β) ≡
           Γ.f' ◁ Γ.β), Γ.(ρ • ρ') ≡ Γ.ρ • Γ.ρ', interchange in Γ. *)
        accept "(Γ.α ▷ Γ.g) • (Γ.f' ◁ Γ.β) ≡ Γ.((f ◁ β) • (α ▷ g'))"
          (SubstitutionReductionEquality
             ( Compose (RightWhisker (ext_r "alpha", ext "g"), LeftWhisker (ext "f'", ext_r "beta")),
               ExtendConRed (Compose (LeftWhisker (tm "f", tr "beta"), RightWhisker (tr "alpha", tm "g'"))) ));
        (* interchange with a 2-input node; Γ.h is one wire, Γ.f Γ.g two. *)
        accept "(Γ.μ ▷ z) • (Γ.h ◁ λ) ≡ (Γ.f Γ.g ◁ λ) • (Γ.μ ▷ z')"
          (SubstitutionReductionEquality
             ( Compose (RightWhisker (ext_r "mu", sb "z"), LeftWhisker (ext "h", sr "lambda")),
               Compose (LeftWhisker (ext_fg, sr "lambda"), RightWhisker (ext_r "mu", sb "z'")) ));
        (* whiskering preserves composition, interchange twice, extend-con-comp
           (Γ.(fg) written as one extension). *)
        accept "((Γ.μ • θ) ▷ z) • (w ◁ λ) ≡ (Γ.(fg) ◁ λ) • (Γ.μ ▷ z') • (θ ▷ z')"
          (SubstitutionReductionEquality
             ( Compose (RightWhisker (Compose (ext_r "mu", sr "theta"), sb "z"), LeftWhisker (sb "w", sr "lambda")),
               Compose
                 ( Compose (LeftWhisker (ExtendConTm (Compose (tm "f", tm "g")), sr "lambda"), RightWhisker (ext_r "mu", sb "z'")),
                   RightWhisker (sr "theta", sb "z'") ) ));
        (* map-rwhisker, extend-con-Red, map-id. *)
        accept "map X[π_U] (Γ.ν • Γ.μ) ≡ 1_{X[π_S]}"
          (TermEquality
             ( Map (SubTy (ty "X", pi_u), Compose (ext_r "nu", ext_r "mu")),
               Id (ctx_s, SubTy (ty "X", pi_s)) ));
        (* sub-comp, extend-con-comp, extend-con-Tm (Γ.f Γ.g π_U ≡ Γ.f π_T ≡
           π_S), map-rwhisker, extend-con-Red, map-id, unit. *)
        accept "k[π_U][Γ.f Γ.g] · map X[π_U] Γ.μ ≡ k[π_S]"
          (TermEquality
             ( Compose (SubTm (SubTm (tm "k", pi_u), ext_fg), Map (SubTy (ty "X", pi_u), ext_r "mu")),
               SubTm (tm "k", pi_s) ));
        (* extend-con-Red in Δ for μ[s] : f[s]g[s] ⇝ h[s] (sub-red,
           sub-pres-comp). *)
        accept "Δ.(μ[s]) ▷ π_{U[s]} ≡ 1_{π_{S[s]}}"
          (SubstitutionReductionEquality
             ( RightWhisker (ExtendConRed (SubRed (tr "mu", sb "s")), Weaken (delta, SubTy (ty "U", sb "s"))),
               Id (Weaken (delta, SubTy (ty "S", sb "s"))) ));
        (* sub-pres-rwhisker, then Γ.(σ ▷ t) ≡ Γ.σ ▷ Γ.t in Δ. *)
        accept "Δ.((α ▷ g)[s]) ≡ Δ.(α[s]) ▷ Δ.(g[s])"
          (SubstitutionReductionEquality
             ( ExtendConRed (SubRed (RightWhisker (tr "alpha", tm "g"), sb "s")),
               RightWhisker (ExtendConRed alpha_s, ExtendConTm (SubTm (tm "g", sb "s"))) ));
        (* rew-red under Δ.(-), then Δ.(s ◁ ρ) ≡ Δ.s ◁ Δ.ρ; the extension
           wires include one for a map. *)
        accept "Δ.(α[s] ▷ map T ρ) ≡ Δ.(map S ρ) ◁ Δ.(α[s'])"
          (SubstitutionReductionEquality
             ( ExtendConRed (RightWhisker (alpha_s, map_ "T" (sr "rho"))),
               LeftWhisker (ExtendConTm (map_ "S" (sr "rho")), ExtendConRed alpha_s') ));
        (* the same, then extend-con-Red: Δ.(…) ▷ π ≡ 1, and Δ.(f[s] · map T ρ)
           π_{T[s']} ≡ π_{S[s]} (extend-con-Tm). *)
        accept "Δ.(α[s] ▷ map T ρ) ▷ π_{T[s']} ≡ 1_{π_{S[s]}}"
          (SubstitutionReductionEquality
             ( RightWhisker (ExtendConRed (RightWhisker (alpha_s, map_ "T" (sr "rho"))), Weaken (delta, SubTy (ty "T", sb "s'"))),
               Id (Weaken (delta, SubTy (ty "S", sb "s"))) ));
        (* extend-con-Tm on a composite with a map: Δ.(f[s]) Δ.(map T ρ) π ≡ π *)
        accept "Δ.(f[s] · map T ρ) π_{T[s']} ≡ π_{S[s]}"
          (SubstitutionEquality
             ( Compose (ExtendConTm (Compose (f_s, map_ "T" (sr "rho"))), Weaken (delta, SubTy (ty "T", sb "s'"))),
               Weaken (delta, SubTy (ty "S", sb "s")) ));
        (* negative *)
        (* θ and θ₂ are distinct; the seam only removes Γ.μ. *)
        reject "(Γ.μ ▷ π_U) • (θ ▷ π_U) ≢ θ₂ ▷ π_U"
          (SubstitutionReductionEquality (Compose (mu_pi, RightWhisker (sr "theta", pi_u)), RightWhisker (sr "theta2", pi_u)));
        (* z sits between the extension wires and π, so no seam forms. *)
        reject "(Γ.μ ▷ z) ▷ π_U ≢ (Γ.μ₂ ▷ z) ▷ π_U (z blocks the seam)"
          (SubstitutionReductionEquality
             ( RightWhisker (RightWhisker (ext_r "mu", sb "z"), pi_u),
               RightWhisker (RightWhisker (ext_r "mu2", sb "z"), pi_u) ));
        (* δ has the boundary of (α ▷ g) • (f' ◁ β) but is another generator. *)
        reject "Γ.((α ▷ g) • (f' ◁ β)) ≢ Γ.δ"
          (SubstitutionReductionEquality
             (ExtendConRed (Compose (RightWhisker (tr "alpha", tm "g"), LeftWhisker (tm "f'", tr "beta"))), ext_r "delta"));
        (* no seam: Γ.μ alone exposes the hidden term. *)
        reject "Γ.μ ≢ Γ.μ₂ (no π, nothing hidden)" (SubstitutionReductionEquality (ext_r "mu", ext_r "mu2"));
        (* Γ.f Γ.g π_U ≡ π_S, not π_T *)
        reject "(Γ.f Γ.g) π_U ≢ Γ.g π_U (π_S vs π_T)"
          (SubstitutionEquality (Compose (ext_fg, pi_u), Compose (ext "g", pi_u)));
      ];
  }

(* ------------------------------------------------------------------ *)
(* 3. Hidden terms: π in declared substitution reductions, maps over   *)
(*    them, and seams at cuts. Term reductions are between single      *)
(*    generators (the decidable fragment).                             *)
(* ------------------------------------------------------------------ *)

let hidden =
  let gamma = Extend (ty "A", Nil) in
  let ctx_s = Extend (ty "S", gamma) and ctx_t = Extend (ty "T", gamma) in
  let pi_s = Weaken (gamma, ty "S") and pi_t = Weaken (gamma, ty "T") in
  let ext x : substitution = ExtendConTm (tm x) in
  let ext_r x : substitution_reduction = ExtendConRed (tr x) in
  (* Γ | S ⊢ t, t', t'', v : T,  ρ, ρ₂ : t ⇝ t',  ρ' : t' ⇝ t'',
     Γ | X ⊢ k, k' : Y,  γ : k ⇝ k',
     Γ.T ⊢ u : Γ,  Γ ⊢ hh : Γ,
     μ : π_T ⇝ π_T,  κ : π_T ⇝ u,  κ' : u ⇝ π_T,
     ω : π_T hh ⇝ π_T (2 → 1),  ω' : π_T ⇝ π_T hh (1 → 2),  ν : π_S ⇝ π_S *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("S", Type gamma);
      ("T", Type gamma);
      ("X", Type gamma);
      ("Y", Type gamma);
      ("t", Term (gamma, ty "S", ty "T"));
      ("t'", Term (gamma, ty "S", ty "T"));
      ("t''", Term (gamma, ty "S", ty "T"));
      ("v", Term (gamma, ty "S", ty "T"));
      ("rho", TermReduction (tm "t", tm "t'"));
      ("rho2", TermReduction (tm "t", tm "t'"));
      ("rho'", TermReduction (tm "t'", tm "t''"));
      ("k", Term (gamma, ty "X", ty "Y"));
      ("k'", Term (gamma, ty "X", ty "Y"));
      ("gamma", TermReduction (tm "k", tm "k'"));
      ("u", Substitution (ctx_t, gamma));
      ("hh", Substitution (gamma, gamma));
      ("mu", SubstitutionReduction (pi_t, pi_t));
      ("kappa", SubstitutionReduction (pi_t, sb "u"));
      ("kappa'", SubstitutionReduction (sb "u", pi_t));
      ("omega", SubstitutionReduction (Compose (pi_t, sb "hh"), pi_t));
      ("omega'", SubstitutionReduction (pi_t, Compose (pi_t, sb "hh")));
      ("nu", SubstitutionReduction (pi_s, pi_s));
    ]
  in
  let pi_t_hh : substitution = Compose (pi_t, sb "hh") in
  let wl x r : substitution_reduction = LeftWhisker (ext x, r) in
  let map_ x r : term = Map (ty x, r) in
  let k_pi_s = SubTm (tm "k", pi_s) in
  {
    title = "Stress 3: hidden terms, maps over seams, cuts";
    signature = sgn;
    tests =
      [
        (* congruence of map; Γ.t ◁ μ ≡ Γ.t' ◁ μ (interchange + extend-con-Red,
           with ρ declared). *)
        accept "map X (Γ.t ◁ μ) ≡ map X (Γ.t' ◁ μ)"
          (TermEquality (map_ "X" (wl "t" (sr "mu")), map_ "X" (wl "t'" (sr "mu"))));
        (* map-lwhisker, then the renaming along ρ • ρ'. *)
        accept "map X (Γ.t ◁ μ) ≡ (map X μ)[Γ.t'']"
          (TermEquality (map_ "X" (wl "t" (sr "mu")), SubTm (map_ "X" (sr "mu"), ext "t''")));
        (* k[π_S] ≡ k[π_T][Γ.t] (extend-con-Tm, sub-comp), rew-tm with
           Γ.t ◁ μ : Γ.t π_T ⇝ Γ.t π_T, renaming t to t'. *)
        accept "k[π_S] · map Y (Γ.t ◁ μ) ≡ map X (Γ.t' ◁ μ) · k[π_S]"
          (TermEquality
             (Compose (k_pi_s, map_ "Y" (wl "t" (sr "mu"))), Compose (map_ "X" (wl "t'" (sr "mu")), k_pi_s)));
        (* rew-tm in Γ.T (k[π_T] · map Y μ ≡ map X μ · k[π_T]), sub-pres-comp,
           map-lwhisker, sub-comp + extend-con-Tm, renaming. *)
        accept "(k[π_T] · map Y μ)[Γ.t] ≡ map X (Γ.t' ◁ μ) · k[π_S]"
          (TermEquality
             ( SubTm (Compose (SubTm (tm "k", pi_t), map_ "Y" (sr "mu")), ext "t"),
               Compose (map_ "X" (wl "t'" (sr "mu")), k_pi_s) ));
        (* rew-red with Γ.t ◁ μ, renaming t to t'. *)
        accept "γ[π_S] ▷ map Y (Γ.t ◁ μ) ≡ map X (Γ.t' ◁ μ) ◁ γ[π_S]"
          (TermReductionEquality
             ( RightWhisker (SubRed (tr "gamma", pi_s), map_ "Y" (wl "t" (sr "mu"))),
               LeftWhisker (map_ "X" (wl "t'" (sr "mu")), SubRed (tr "gamma", pi_s)) ));
        (* sub-pres-rwhisker, sub-comp + extend-con-Tm (γ[π_T][Γ.t] ≡ γ[π_S]),
           map-lwhisker, rew-red, renaming along ρ • ρ'. *)
        accept "(γ[π_T] ▷ map Y μ)[Γ.t] ≡ map X (Γ.t'' ◁ μ) ◁ γ[π_S]"
          (TermReductionEquality
             ( SubRed (RightWhisker (SubRed (tr "gamma", pi_t), map_ "Y" (sr "mu")), ext "t"),
               LeftWhisker (map_ "X" (wl "t''" (sr "mu")), SubRed (tr "gamma", pi_s)) ));
        (* ω's boundaries both start with π_T, so t stays hidden: renaming. *)
        accept "Γ.t ◁ ω ≡ Γ.t'' ◁ ω (2 → 1 node, renaming along ρ • ρ')"
          (SubstitutionReductionEquality (wl "t" (sr "omega"), wl "t''" (sr "omega")));
        (* extend-con-Red whiskered by hh (Γ.ρ ▷ π_T hh ≡ 1 ▷ hh ≡ 1), unit,
           renaming. The cut is Γ.t' π_T hh on both sides. *)
        accept "(Γ.ρ ▷ π_T hh) • (Γ.t' ◁ ω) ≡ Γ.t ◁ ω"
          (SubstitutionReductionEquality
             (Compose (RightWhisker (ext_r "rho", pi_t_hh), wl "t'" (sr "omega")), wl "t" (sr "omega")));
        (* whiskering preserves composition, renaming. *)
        accept "(Γ.t ◁ ω') • (Γ.t ◁ ω) ≡ Γ.t' ◁ (ω' • ω)"
          (SubstitutionReductionEquality
             (Compose (wl "t" (sr "omega'"), wl "t" (sr "omega")), wl "t'" (Compose (sr "omega'", sr "omega"))));
        (* cut π_S above the seam Γ.t π_T, extend-con-Red, whiskering preserves
           composition, renaming. *)
        accept "ν • (Γ.t ◁ (ω' • ω)) • (Γ.ρ ▷ π_T) ≡ ν • (Γ.t' ◁ ω') • (Γ.t' ◁ ω)"
          (SubstitutionReductionEquality
             ( Compose (Compose (sr "nu", wl "t" (Compose (sr "omega'", sr "omega"))), RightWhisker (ext_r "rho", pi_t)),
               Compose (Compose (sr "nu", wl "t'" (sr "omega'")), wl "t'" (sr "omega")) ));
        (* interchange (Γ.ρ ▷ u after Γ.t ◁ κ ≡ (Γ.ρ ▷ π_T) • (Γ.t' ◁ κ)),
           extend-con-Red, whiskering preserves composition, renaming. *)
        accept "(Γ.t ◁ κ) • (Γ.ρ ▷ u) • (Γ.t' ◁ κ') ≡ Γ.t ◁ (κ • κ')"
          (SubstitutionReductionEquality
             ( Compose (Compose (wl "t" (sr "kappa"), RightWhisker (ext_r "rho", sb "u")), wl "t'" (sr "kappa'")),
               wl "t" (Compose (sr "kappa", sr "kappa'")) ));
        (* both sides are Γ.t' ◁ κ by interchange + extend-con-Red: different
           reductions ρ, ρ₂ hidden in a seam. *)
        accept "(Γ.t ◁ κ) • (Γ.ρ ▷ u) ≡ (Γ.t ◁ κ) • (Γ.ρ₂ ▷ u) (ρ, ρ₂ both cancel)"
          (SubstitutionReductionEquality
             ( Compose (wl "t" (sr "kappa"), RightWhisker (ext_r "rho", sb "u")),
               Compose (wl "t" (sr "kappa"), RightWhisker (ext_r "rho2", sb "u")) ));
        (* map congruence over: extend-con-Red whiskered by hh, unit, whiskering
           preserves composition, renaming. *)
        accept "map X ((Γ.t ◁ ω') • (Γ.ρ ▷ π_T hh) • (Γ.t' ◁ ω)) ≡ map X (Γ.t ◁ (ω' • ω))"
          (TermEquality
             ( map_ "X"
                 (Compose (Compose (wl "t" (sr "omega'"), RightWhisker (ext_r "rho", pi_t_hh)), wl "t'" (sr "omega"))),
               map_ "X" (wl "t" (Compose (sr "omega'", sr "omega"))) ));
        (* map-comp, whiskering preserves composition, renaming. *)
        accept "map X (Γ.t ◁ ω') · map X (Γ.t' ◁ ω) ≡ map X (Γ.t ◁ (ω' • ω))"
          (TermEquality
             ( Compose (map_ "X" (wl "t" (sr "omega'")), map_ "X" (wl "t'" (sr "omega"))),
               map_ "X" (wl "t" (Compose (sr "omega'", sr "omega"))) ));
        (* map congruence over extend-con-Red at a cut, unit. *)
        accept "map X (ν • (Γ.ρ ▷ π_T)) ≡ map X ν"
          (TermEquality (map_ "X" (Compose (sr "nu", RightWhisker (ext_r "rho", pi_t))), map_ "X" (sr "nu")));
        (* map-comp at a cut where the first map ends on π_S and the second
           starts on the seam Γ.t π_T; extend-con-Red; renaming. *)
        accept "map X ν · map X (Γ.t ◁ μ) · map X (Γ.ρ ▷ π_T) ≡ map X (ν • (Γ.t' ◁ μ))"
          (TermEquality
             ( Compose (Compose (map_ "X" (sr "nu"), map_ "X" (wl "t" (sr "mu"))), map_ "X" (RightWhisker (ext_r "rho", pi_t))),
               map_ "X" (Compose (sr "nu", wl "t'" (sr "mu"))) ));
        (* negative *)
        reject "map X (Γ.t ◁ μ) ≢ map X (Γ.v ◁ μ) (no reductions connect t and v)"
          (TermEquality (map_ "X" (wl "t" (sr "mu")), map_ "X" (wl "v" (sr "mu"))));
        (* u is not π_T, so Γ.t is exposed: no cancellation. *)
        reject "Γ.ρ ▷ u ≢ Γ.ρ₂ ▷ u (no seam)"
          (SubstitutionReductionEquality (RightWhisker (ext_r "rho", sb "u"), RightWhisker (ext_r "rho2", sb "u")));
        (* ω' • ω : π_T ⇝ π_T is not μ, and not the identity. *)
        reject "Γ.t ◁ (ω' • ω) ≢ Γ.t ◁ μ"
          (SubstitutionReductionEquality (wl "t" (Compose (sr "omega'", sr "omega")), wl "t" (sr "mu")));
        reject "map X (Γ.t ◁ (ω' • ω)) ≢ 1_{X[π_S]}"
          (TermEquality (map_ "X" (wl "t" (Compose (sr "omega'", sr "omega"))), Id (ctx_s, SubTy (ty "X", pi_s))));
        (* γ[π_S] ▷ map Y (Γ.v ◁ μ) moves to map X (Γ.v ◁ μ), not (Γ.t ◁ μ). *)
        reject "γ[π_S] ▷ map Y (Γ.v ◁ μ) ≢ map X (Γ.t ◁ μ) ◁ γ[π_S]"
          (TermReductionEquality
             ( RightWhisker (SubRed (tr "gamma", pi_s), map_ "Y" (wl "v" (sr "mu"))),
               LeftWhisker (map_ "X" (wl "t" (sr "mu")), SubRed (tr "gamma", pi_s)) ));
      ];
  }

(* ------------------------------------------------------------------ *)
(* 4. Deeper contexts, multi-wire substitution reductions, Weaken      *)
(* ------------------------------------------------------------------ *)

let deep =
  let g1 = Extend (ty "A", Nil) in
  let g2 = Extend (ty "B", g1) in
  let g3 = Extend (ty "E", g2) in
  let theta = Extend (ty "C", Nil) in
  let pi_e = Weaken (g2, ty "E") and pi_b = Weaken (g1, ty "B") in
  (* Θ ⊢ p : Γ₂,  Γ₂ ⊢ q, q' : Γ₁,  Θ ⊢ r : Γ₁,  Θ ⊢ x : Γ₃,  Γ₁ ⊢ y, y' : Γ₁,
     φ : pq ⇝ r (2 → 1),  ψ : r ⇝ pq (1 → 2),  σ : q ⇝ q',  φ' : pq' ⇝ r,
     λ : y ⇝ y',  χ : x π_E ⇝ p,
     Γ₁ | S ⊢ f, f' : T,  α : f ⇝ f',  Γ₂ | W ⊢ m, m' : W,  ε : m ⇝ m' *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type g1);
      ("E", Type g2);
      ("C", Type Nil);
      ("S", Type g1);
      ("T", Type g1);
      ("W", Type g2);
      ("p", Substitution (theta, g2));
      ("q", Substitution (g2, g1));
      ("q'", Substitution (g2, g1));
      ("r", Substitution (theta, g1));
      ("x", Substitution (theta, g3));
      ("y", Substitution (g1, g1));
      ("y'", Substitution (g1, g1));
      ("phi", SubstitutionReduction (Compose (sb "p", sb "q"), sb "r"));
      ("psi", SubstitutionReduction (sb "r", Compose (sb "p", sb "q")));
      ("sigma", SubstitutionReduction (sb "q", sb "q'"));
      ("phi'", SubstitutionReduction (Compose (sb "p", sb "q'"), sb "r"));
      ("lambda", SubstitutionReduction (sb "y", sb "y'"));
      ("chi", SubstitutionReduction (Compose (sb "x", pi_e), sb "p"));
      ("f", Term (g1, ty "S", ty "T"));
      ("f'", Term (g1, ty "S", ty "T"));
      ("alpha", TermReduction (tm "f", tm "f'"));
      ("m", Term (g2, ty "W", ty "W"));
      ("m'", Term (g2, ty "W", ty "W"));
      ("eps", TermReduction (tm "m", tm "m'"));
    ]
  in
  let pq : substitution = Compose (sb "p", sb "q") in
  let map_ x r : term = Map (ty x, r) in
  let phi_y : substitution_reduction = RightWhisker (sr "phi", sb "y") in
  let r_lambda : substitution_reduction = LeftWhisker (sb "r", sr "lambda") in
  {
    title = "Stress 4: deeper contexts, multi-wire substitution reductions";
    signature = sgn;
    tests =
      [
        (* map-comp on a 2 → 1 node followed by a 1 → 2 node. *)
        accept "map T (φ • ψ) ≡ map T φ · map T ψ"
          (TermEquality (map_ "T" (Compose (sr "phi", sr "psi")), Compose (map_ "T" (sr "phi"), map_ "T" (sr "psi"))));
        (* map-comp, map-lwhisker ((map T σ)[p] ≡ map T (p ◁ σ)). *)
        accept "map T ((p ◁ σ) • φ') ≡ (map T σ)[p] · map T φ'"
          (TermEquality
             ( map_ "T" (Compose (LeftWhisker (sb "p", sr "sigma"), sr "phi'")),
               Compose (SubTm (map_ "T" (sr "sigma"), sb "p"), map_ "T" (sr "phi'")) ));
        (* interchange with a 2-input node, map-comp, map-lwhisker, map-rwhisker. *)
        accept "map T ((φ ▷ y) • (r ◁ λ)) ≡ (map T λ)[pq] · map T[y'] φ"
          (TermEquality
             ( map_ "T" (Compose (phi_y, r_lambda)),
               Compose (SubTm (map_ "T" (sr "lambda"), pq), Map (SubTy (ty "T", sb "y'"), sr "phi")) ));
        (* interchange with a 2-input node in the 2-category of contexts. *)
        accept "(φ ▷ y) • (r ◁ λ) ≡ (pq ◁ λ) • (φ ▷ y')"
          (SubstitutionReductionEquality
             (Compose (phi_y, r_lambda), Compose (LeftWhisker (pq, sr "lambda"), RightWhisker (sr "phi", sb "y'"))));
        (* sub-comp (f[q][p] ≡ f[pq]), rew-tm with φ : pq ⇝ r. *)
        accept "f[q][p] · map T φ ≡ map S φ · f[r]"
          (TermEquality
             ( Compose (SubTm (SubTm (tm "f", sb "q"), sb "p"), map_ "T" (sr "phi")),
               Compose (map_ "S" (sr "phi"), SubTm (tm "f", sb "r")) ));
        (* sub on a whisker, map-lwhisker, sub-comp, rew-red with p ◁ σ. *)
        accept "(α[q] ▷ map T σ)[p] ≡ map S (p ◁ σ) ◁ α[p q']"
          (TermReductionEquality
             ( SubRed (RightWhisker (SubRed (tr "alpha", sb "q"), map_ "T" (sr "sigma")), sb "p"),
               LeftWhisker (map_ "S" (LeftWhisker (sb "p", sr "sigma")), SubRed (tr "alpha", Compose (sb "p", sb "q'"))) ));
        (* rew-red with φ, then with ψ; the maps stay two wires. *)
        accept "(α[pq] ▷ map T φ) ▷ map T ψ ≡ map S φ ◁ (map S ψ ◁ α[pq])"
          (TermReductionEquality
             ( RightWhisker (RightWhisker (SubRed (tr "alpha", pq), map_ "T" (sr "phi")), map_ "T" (sr "psi")),
               LeftWhisker (map_ "S" (sr "phi"), LeftWhisker (map_ "S" (sr "psi"), SubRed (tr "alpha", pq))) ));
        (* sub-comp, map-rwhisker (map T[q] χ ≡ map T (χ ▷ q)), rew-tm with
           χ ▷ q : xπ_E q ⇝ pq. *)
        accept "f[q][x π_E] · map T[q] χ ≡ map S (χ ▷ q) · f[pq]"
          (TermEquality
             ( Compose (SubTm (SubTm (tm "f", sb "q"), Compose (sb "x", pi_e)), Map (SubTy (ty "T", sb "q"), sr "chi")),
               Compose (map_ "S" (RightWhisker (sr "chi", sb "q")), SubTm (tm "f", pq)) ));
        (* rew-red in Γ₂-types with χ, the domain of χ contains π_E. *)
        accept "ε[x π_E] ▷ map W χ ≡ map W χ ◁ ε[p]"
          (TermReductionEquality
             ( RightWhisker (SubRed (tr "eps", Compose (sb "x", pi_e)), map_ "W" (sr "chi")),
               LeftWhisker (map_ "W" (sr "chi"), SubRed (tr "eps", sb "p")) ));
        (* sub-comp three levels deep, map-rwhisker twice, rew-red with χ ▷ π_B. *)
        accept "α[π_B][π_E][x] ▷ map T[π_B] χ ≡ map S (χ ▷ π_B) ◁ α[p π_B]"
          (TermReductionEquality
             ( RightWhisker
                 (SubRed (SubRed (SubRed (tr "alpha", pi_b), pi_e), sb "x"), Map (SubTy (ty "T", pi_b), sr "chi")),
               LeftWhisker (map_ "S" (RightWhisker (sr "chi", pi_b)), SubRed (tr "alpha", Compose (sb "p", pi_b))) ));
        (* extend-con-Red in Γ₂ for α[π_B], whiskered by π_B afterwards. *)
        accept "(Γ₂.(α[π_B]) ▷ π_{T[π_B]}) ▷ π_B ≡ 1_{π_{S[π_B]} π_B}"
          (SubstitutionReductionEquality
             ( RightWhisker (RightWhisker (ExtendConRed (SubRed (tr "alpha", pi_b)), Weaken (g2, SubTy (ty "T", pi_b))), pi_b),
               Id (Compose (Weaken (g2, SubTy (ty "S", pi_b)), pi_b)) ));
        (* map over extend-con-Red in Γ₂ (map-id after the seam cancels). *)
        accept "map W[π_{T[π_B]}] (Γ₂.(α[π_B])) ≡ 1"
          ~extra:Signature.[ ("W2", Type g2) ]
          (TermEquality
             ( Map (SubTy (ty "W2", Weaken (g2, SubTy (ty "T", pi_b))), ExtendConRed (SubRed (tr "alpha", pi_b))),
               Id (Extend (SubTy (ty "S", pi_b), g2), SubTy (ty "W2", Weaken (g2, SubTy (ty "S", pi_b)))) ));
        (* negative *)
        (* ψ looks like an inverse of φ but is not declared as one. *)
        reject "map T (φ • ψ) ≢ 1_{T[pq]} (ψ is not φ⁻¹)"
          (TermEquality (map_ "T" (Compose (sr "phi", sr "psi")), Id (theta, SubTy (ty "T", pq))));
        reject "ψ • φ ≢ 1_r" (SubstitutionReductionEquality (Compose (sr "psi", sr "phi"), Id (sb "r")));
        reject "(p ◁ σ) • φ' ≢ φ" (SubstitutionReductionEquality (Compose (LeftWhisker (sb "p", sr "sigma"), sr "phi'"), sr "phi"));
        (* rew-tm with ψ : r ⇝ pq (a 1 → 2 node), sub-comp. *)
        accept "f[r] · map T ψ ≡ map S ψ · f[q][p]"
          (TermEquality
             ( Compose (SubTm (tm "f", sb "r"), map_ "T" (sr "psi")),
               Compose (map_ "S" (sr "psi"), SubTm (SubTm (tm "f", sb "q"), sb "p")) ));
        (* f and f' are only connected by the 2-cell α, not equal. *)
        reject "f[r] · map T ψ ≢ map S ψ · f'[pq] (f is not f')"
          (TermEquality
             ( Compose (SubTm (tm "f", sb "r"), map_ "T" (sr "psi")),
               Compose (map_ "S" (sr "psi"), SubTm (tm "f'", pq)) ));
        reject "ε[x π_E] ▷ map W χ ≢ ε[x π_E] ▷ map W χ' (distinct χ, χ')"
          ~extra:Signature.[ ("chi'", SubstitutionReduction (Compose (sb "x", pi_e), sb "p")) ]
          (TermReductionEquality
             ( RightWhisker (SubRed (tr "eps", Compose (sb "x", pi_e)), map_ "W" (sr "chi")),
               RightWhisker (SubRed (tr "eps", Compose (sb "x", pi_e)), map_ "W" (sr "chi'")) ));
      ];
  }

let suites = [ maps; comprehension; hidden; deep ]

