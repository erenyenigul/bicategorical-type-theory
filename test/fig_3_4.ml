open Bicategorical_tt
open Syntax
open Util

(* Figure 3.4: comprehension *)

let suite =
  let gamma = Extend (BaseTy "A", Nil) in
  let delta = Extend (BaseTy "B", gamma) in
  let ctx_s = Extend (BaseTy "S", gamma) and ctx_t = Extend (BaseTy "T", gamma) in
  (* weakenings π, and the extensions Γ.t *)
  let pi_r = Weaken (gamma, BaseTy "R") and pi_s = Weaken (gamma, BaseTy "S") and pi_t = Weaken (gamma, BaseTy "T") in
  let ext_t = ExtendConTm (Var "t") and ext_t' = ExtendConTm (Var "t'") and ext_t'' = ExtendConTm (Var "t''") in
  let ext_rho = ExtendConRed (Var "rho") and ext_rho' = ExtendConRed (Var "rho'") in
  (* Γ | R ⊢ r, r' : S,  Γ | S ⊢ t, t', t'' : T,
     Γ.S ⊢ w : Γ.T,  Γ.T ⊢ u, u' : Γ, and reductions on and between these wires *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type gamma);
      ("R", Type gamma);
      ("S", Type gamma);
      ("T", Type gamma);
      ("r", Term (gamma, BaseTy "R", BaseTy "S"));
      ("r'", Term (gamma, BaseTy "R", BaseTy "S"));
      ("t", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t'", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t''", Term (gamma, BaseTy "S", BaseTy "T"));
      ("v", Term (gamma, BaseTy "S", BaseTy "T"));  (* no reduction connects v to t *)
      ("sigma", TermReduction (Var "r", Var "r'"));
      ("rho", TermReduction (Var "t", Var "t'"));
      ("rho'", TermReduction (Var "t'", Var "t''"));
      ("u", Substitution (ctx_t, gamma));
      ("u'", Substitution (ctx_t, gamma));
      ("w", Substitution (ctx_s, ctx_t));
      ("nu", SubstitutionReduction (pi_s, pi_s));
      ("nu2", SubstitutionReduction (pi_s, pi_s));
      ("mu", SubstitutionReduction (pi_t, pi_t));
      ("kappa", SubstitutionReduction (pi_t, Var "u"));
      ("theta", SubstitutionReduction (ext_t, Var "w"));
      ("theta'", SubstitutionReduction (Var "w", ext_t));
    ]
  in
  (* Γ.ρ ▷ π_T, Γ.ρ' ▷ π_T: the seams that cancel to 1_{π_S} *)
  let seam : substitution_reduction = RightWhisker (ext_rho, pi_t) in
  let seam' : substitution_reduction = RightWhisker (ext_rho', pi_t) in
  (* Γ.t ◁ μ, Γ.t' ◁ μ, Γ.t'' ◁ μ *)
  let t_mu : substitution_reduction = LeftWhisker (ext_t, Var "mu") in
  let t'_mu : substitution_reduction = LeftWhisker (ext_t', Var "mu") in
  let t''_mu : substitution_reduction = LeftWhisker (ext_t'', Var "mu") in
  let v_mu : substitution_reduction = LeftWhisker (ExtendConTm (Var "v"), Var "mu") in
  {
    title = "Figure 3.4: comprehension";
    signature = sgn;
    tests =
    [
      accept "extend-con-Ty: Γ.T ctx" (Context ctx_t);
      accept "extend-con-Ty: π_{Γ.T} : Γ" (Substitution pi_t);
      accept "extend-con-Tm: Γ.t : Γ.T" (Substitution ext_t);
      accept "extend-con-Tm: (Γ.t) π_{Γ.T} ≡ π_{Γ.S}"
        (SubstitutionEquality (Compose (ext_t, pi_t), pi_s));
      accept "extend-con-Red: Γ.ρ : Γ.t ⇝ Γ.t'" (SubstitutionReduction ext_rho);
      accept "extend-con-Red: Γ.ρ ▷ π_{Γ.T} ≡ 1_{π_{Γ.S}}"
        (SubstitutionReductionEquality (seam, Id pi_s));
      accept "extend-con-id: Γ.1_T ≡ 1_{Γ.T}"
        (SubstitutionEquality (ExtendConTm (Id (gamma, BaseTy "T")), Id ctx_t));
      accept "extend-con-comp: (Γ.s)(Γ.t) ≡ Γ.(st)"
        (SubstitutionEquality (Compose (ExtendConTm (Var "r"), ext_t), ExtendConTm (Compose (Var "r", Var "t"))));
      accept "Γ.1_t ≡ 1_{Γ.t}" (SubstitutionReductionEquality (ExtendConRed (Id (Var "t")), Id ext_t));
      accept "Γ.(ρ • ρ') ≡ Γ.ρ • Γ.ρ'"
        (SubstitutionReductionEquality (ExtendConRed (Compose (Var "rho", Var "rho'")), Compose (ext_rho, ext_rho')));
      accept "Γ.(σ ▷ t) ≡ Γ.σ ▷ Γ.t"
        (SubstitutionReductionEquality
           (ExtendConRed (RightWhisker (Var "sigma", Var "t")), RightWhisker (ExtendConRed (Var "sigma"), ext_t)));
      accept "Γ.(s ◁ ρ) ≡ Γ.s ◁ Γ.ρ"
        (SubstitutionReductionEquality
           (ExtendConRed (LeftWhisker (Var "r", Var "rho")), LeftWhisker (ExtendConTm (Var "r"), ext_rho)));
      accept "Γ.(σ ▷ t) ▷ π_{Γ.T} ≡ 1_{π_{Γ.R}} (a run of Exts cancels)"
        (SubstitutionReductionEquality
           (RightWhisker (ExtendConRed (RightWhisker (Var "sigma", Var "t")), pi_t), Id pi_r));
      (* derived from interchange + extend-con-Red, with κ : π_{Γ.T} ⇝ u:
         (Γ.ρ ▷ π) • (Γ.t' ◁ κ) ≡ (Γ.t ◁ κ) • (Γ.ρ ▷ u), and Γ.ρ ▷ π ≡ 1 *)
      accept "Γ.t' ◁ κ ≡ (Γ.t ◁ κ) • (Γ.ρ ▷ u) (seam absorbs Γ.ρ)"
        (SubstitutionReductionEquality
           ( LeftWhisker (ext_t', Var "kappa"),
             Compose (LeftWhisker (ext_t, Var "kappa"), RightWhisker (ext_rho, Var "u")) ));
      (* left whiskering across the seam: Γ.t's Ext cancels against a leading π
         on some levels and not others, so offsets shift per level *)
      accept "Γ.t ◁ (κ • λ) then θ ▷ u' interchanges with (Γ.t ◁ κ) • (θ ▷ u) • (w ◁ λ)"
        ~extra:Signature.[ ("lambda", SubstitutionReduction (Var "u", Var "u'")) ]
        (SubstitutionReductionEquality
           ( Compose (LeftWhisker (ext_t, Compose (Var "kappa", Var "lambda")), RightWhisker (Var "theta", Var "u'")),
             Compose
               ( Compose (LeftWhisker (ext_t, Var "kappa"), RightWhisker (Var "theta", Var "u")),
                 LeftWhisker (Var "w", Var "lambda") ) ));
      (* interchange where one order creates an Ext·π cancellation between
         the two slices: θ' : w ⇝ Γ.t next to κ : π ⇝ u *)
      accept "(w ◁ κ) • (θ' ▷ u) ≡ (θ' ▷ π) • (Γ.t ◁ κ) (swap creates Ext·π)"
        (SubstitutionReductionEquality
           ( Compose (LeftWhisker (Var "w", Var "kappa"), RightWhisker (Var "theta'", Var "u")),
             Compose (RightWhisker (Var "theta'", pi_t), LeftWhisker (ext_t, Var "kappa")) ));
      (* interchange where μ acts on π_T in one order and on the cancelled
         π_S = Γ.t·π_T in the other, so the two orders have different shapes *)
      accept "(w ◁ μ) • (θ' ▷ π) ≡ (θ' ▷ π) • (Γ.t ◁ μ) (μ : π ⇝ π, both orders cross the seam)"
        (SubstitutionReductionEquality
           ( Compose (LeftWhisker (Var "w", Var "mu"), RightWhisker (Var "theta'", pi_t)),
             Compose (RightWhisker (Var "theta'", pi_t), t_mu) ));
      (* derived: interchange + extend-con-Red give Γ.t ◁ μ ≡ Γ.t' ◁ μ whenever
         some ρ : t ⇝ t' exists (critical pair of A1b with extend-con-Red) *)
      accept "(Γ.t ◁ μ) • (Γ.ρ ▷ π) ≡ Γ.t' ◁ μ (μ : π ⇝ π)"
        (SubstitutionReductionEquality (Compose (t_mu, seam), t'_mu));
      (* Cuts: two diagrams are composed, and one ends in a seam Γ.t π_T while
         the other starts with the single wire π_S (equal 1-cells, different
         words). ν : π_S ⇝ π_S. *)
      accept "(Γ.ρ ▷ π) • ν ≡ ν (cut: seam above, π_S below)"
        (SubstitutionReductionEquality (Compose (seam, Var "nu"), Var "nu"));
      accept "ν • (Γ.ρ ▷ π) ≡ ν (cut: π_S above, seam below)"
        (SubstitutionReductionEquality (Compose (Var "nu", seam), Var "nu"));
      accept "(Γ.ρ ▷ π) • ν • (Γ.ρ' ▷ π) ≡ ν (both cuts)"
        (SubstitutionReductionEquality (Compose (Compose (seam, Var "nu"), seam'), Var "nu"));
      accept "ν • (Γ.ρ ▷ π) • ν ≡ ν • ν"
        (SubstitutionReductionEquality (Compose (Compose (Var "nu", seam), Var "nu"), Compose (Var "nu", Var "nu")));
      accept "(ν • (Γ.t ◁ μ)) • (Γ.ρ ▷ π) ≡ ν • (Γ.t' ◁ μ)"
        (SubstitutionReductionEquality (Compose (Compose (Var "nu", t_mu), seam), Compose (Var "nu", t'_mu)));
      accept "ν • (Γ.t ◁ μ) • (Γ.ρ ▷ π) • (Γ.ρ' ▷ π) ≡ ν • (Γ.t'' ◁ μ)"
        (SubstitutionReductionEquality
           (Compose (Compose (Compose (Var "nu", t_mu), seam), seam'), Compose (Var "nu", t''_mu)));
      accept "((Γ.t ◁ μ) • (Γ.ρ ▷ π)) • ν ≡ (Γ.t' ◁ μ) • ν"
        (SubstitutionReductionEquality (Compose (Compose (t_mu, seam), Var "nu"), Compose (t'_mu, Var "nu")));
      accept "((Γ.t ◁ μ) • ν) • (Γ.t ◁ μ) ≡ (Γ.t ◁ μ) • (ν • (Γ.t ◁ μ)) (associativity across cuts)"
        (SubstitutionReductionEquality
           (Compose (Compose (t_mu, Var "nu"), t_mu), Compose (t_mu, Compose (Var "nu", t_mu))));
      accept "1_{π_S} • (Γ.t ◁ μ) ≡ Γ.t ◁ μ (identity at a cut)"
        (SubstitutionReductionEquality (Compose (Id pi_s, t_mu), t_mu));
      accept "(Γ.t ◁ μ) • 1_{π_S} ≡ Γ.t ◁ μ (identity at a cut)"
        (SubstitutionReductionEquality (Compose (t_mu, Id pi_s), t_mu));
      accept "ν • (Γ.t' ◁ κ) ≡ ν • (Γ.t ◁ κ) • (Γ.ρ ▷ u) (κ : π ⇝ u, cut then seam)"
        (SubstitutionReductionEquality
           ( Compose (Var "nu", LeftWhisker (ext_t', Var "kappa")),
             Compose (Var "nu", Compose (LeftWhisker (ext_t, Var "kappa"), RightWhisker (ext_rho, Var "u"))) ));
      accept "(Γ.ρ ▷ π) • ν • (Γ.t' ◁ μ) ≡ ν • (Γ.t' ◁ μ) (a cut on each side of ν)"
        (SubstitutionReductionEquality (Compose (Compose (seam, Var "nu"), t'_mu), Compose (Var "nu", t'_mu)));
      (* connectivity from the signature: a declared ρ : t ⇝ t' gives
         Γ.t ◁ μ ≡ (Γ.t ◁ μ) • (Γ.ρ ▷ π) ≡ Γ.t' ◁ μ, since Γ.ρ ▷ π ≡ 1,
         even when the diagram does not contain Γ.ρ *)
      accept "Γ.t ◁ μ ≡ Γ.t' ◁ μ (ρ : t ⇝ t' declared, not used)"
        (SubstitutionReductionEquality (t_mu, t'_mu));
      accept "Γ.t' ◁ μ ≡ Γ.t ◁ μ (against the direction of ρ)"
        (SubstitutionReductionEquality (t'_mu, t_mu));
      accept "Γ.t ◁ μ ≡ Γ.t'' ◁ μ (chain ρ : t ⇝ t', ρ' : t' ⇝ t'')"
        (SubstitutionReductionEquality (t_mu, t''_mu));
      accept "Γ.t ◁ μ ≡ Γ.x ◁ μ (zigzag t ⇝ t' ⇜ x)"
        ~extra:Signature.[ ("x", Term (gamma, BaseTy "S", BaseTy "T")); ("rho_x", TermReduction (Var "x", Var "t'")) ]
        (SubstitutionReductionEquality (t_mu, LeftWhisker (ExtendConTm (Var "x"), Var "mu")));
      accept "ν • (Γ.t ◁ μ) ≡ ν • (Γ.t' ◁ μ) (ρ declared; cut: π_S above, seam below)"
        (SubstitutionReductionEquality (Compose (Var "nu", t_mu), Compose (Var "nu", t'_mu)));
      accept "(Γ.t ◁ μ) • ν ≡ (Γ.t' ◁ μ) • ν (ρ declared; cut: seam above, π_S below)"
        (SubstitutionReductionEquality (Compose (t_mu, Var "nu"), Compose (t'_mu, Var "nu")));
      (* t stays hidden as long as dom μ and cod μ start with π_T, whatever follows *)
      accept "Γ.t ◁ μ₂ ≡ Γ.t' ◁ μ₂ (μ₂ : π_T · h ⇝ π_T · h', ρ declared)"
        ~extra:Signature.[
          ("h", Substitution (gamma, gamma));
          ("h'", Substitution (gamma, gamma));
          ("mu2", SubstitutionReduction (Compose (pi_t, Var "h"), Compose (pi_t, Var "h'")));
        ]
        (SubstitutionReductionEquality (LeftWhisker (ext_t, Var "mu2"), LeftWhisker (ext_t', Var "mu2")));
      (* only the ends of the wire matter: t is visible between κ and κ' *)
      accept "Γ.t ◁ (κ • κ') ≡ Γ.t' ◁ (κ • κ') (κ' : u ⇝ π_T, ρ declared)"
        ~extra:Signature.[ ("kappa'", SubstitutionReduction (Var "u", pi_t)) ]
        (SubstitutionReductionEquality
           ( LeftWhisker (ext_t, Compose (Var "kappa", Var "kappa'")),
             LeftWhisker (ext_t', Compose (Var "kappa", Var "kappa'")) ));
      (* negative *)
      reject "Γ.t ◁ κ ≢ Γ.t' ◁ κ (κ : π_T ⇝ u; the codomain Γ.t · u exposes t)"
        (SubstitutionReductionEquality (LeftWhisker (ext_t, Var "kappa"), LeftWhisker (ext_t', Var "kappa")));
      reject "Γ.t ◁ μ ≢ Γ.v ◁ μ (no reductions connect t and v)"
        (SubstitutionReductionEquality (t_mu, v_mu));
      reject "(Γ.t ◁ μ) • ν ≢ ν • (Γ.t ◁ μ) (ν consumes μ's output after the seam)"
        (SubstitutionReductionEquality (Compose (t_mu, Var "nu"), Compose (Var "nu", t_mu)));
      reject "(Γ.ρ ▷ g) ▷ π ≢ (Γ.ρ₂ ▷ g) ▷ π (g blocks the cancellation)"
        ~extra:Signature.[ ("g", Substitution (ctx_t, ctx_t)); ("rho2", TermReduction (Var "t", Var "t'")) ]
        (SubstitutionReductionEquality
           ( RightWhisker (RightWhisker (ext_rho, Var "g"), pi_t),
             RightWhisker (RightWhisker (ExtendConRed (Var "rho2"), Var "g"), pi_t) ));
      reject "θ ▷ π ≢ θ₂ ▷ π (θ : Γ.t ⇝ w is not a Γ.r, so no cancellation)"
        ~extra:Signature.[ ("theta2", SubstitutionReduction (ext_t, Var "w")) ]
        (SubstitutionReductionEquality
           (RightWhisker (Var "theta", pi_t), RightWhisker (Var "theta2", pi_t)));
      reject "ν • (Γ.t ◁ μ) ≢ ν • (Γ.v ◁ μ) (no reductions connect t and v; cut: π_S above, seam below)"
        (SubstitutionReductionEquality (Compose (Var "nu", t_mu), Compose (Var "nu", v_mu)));
      reject "(Γ.t ◁ μ) • ν ≢ (Γ.v ◁ μ) • ν (no reductions connect t and v; cut: seam above, π_S below)"
        (SubstitutionReductionEquality (Compose (t_mu, Var "nu"), Compose (v_mu, Var "nu")));
      reject "ν • (Γ.ρ ▷ π) ≢ ν₂ (distinct generators at a cut)"
        (SubstitutionReductionEquality (Compose (Var "nu", seam), Var "nu2"));
      reject "(Γ.ρ ▷ π) • ν ≢ ν₂ (distinct generators at a cut)"
        (SubstitutionReductionEquality (Compose (seam, Var "nu"), Var "nu2"));
      reject "ν • (Γ.ρ ▷ π) • ν ≢ ν (one node against two)"
        (SubstitutionReductionEquality (Compose (Compose (Var "nu", seam), Var "nu"), Var "nu"));
      reject "(Γ.ρ ▷ π) • ν ≢ ν • ν (one node against two)"
        (SubstitutionReductionEquality (Compose (seam, Var "nu"), Compose (Var "nu", Var "nu")));
      reject "(Γ.t ◁ κ) • ν is ill-typed (κ ends on u, ν starts on π_S)"
        (SubstitutionReduction (Compose (LeftWhisker (ext_t, Var "kappa"), Var "nu")));
      reject "extension by a type from another context" (Context (Extend (BaseTy "T", delta)));
      reject "(Γ.t) π_{Γ.T} ≢ π_{Γ.T}" (SubstitutionEquality (Compose (ext_t, pi_t), pi_t));
    ];
  }
