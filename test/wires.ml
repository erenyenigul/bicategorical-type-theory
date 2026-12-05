open Bicategorical_tt
open Syntax
open Util

(* Wire tests. Unlike the figure suites, these do not instantiate an
   inference rule: each checks how 1-cell rewriting (Ext·π cancellation,
   map-comp) interacts with the wires of a diagram, which the checker must
   get right for derivably equal 2-cells to compare equal. *)

(* ------------------------------------------------------------------ *)
(* Seams inside whiskered substitutions                                *)
(*                                                                     *)
(* A whiskered 1-cell has no slices attached to its interior, so an    *)
(* Ext·π seam inside it may be cancelled before the diagram is built.  *)
(* Only the junction with the reduction's boundary must stay raw.      *)
(* ------------------------------------------------------------------ *)

let seams =
  let gamma = Extend (BaseTy "A", Nil) in
  let ctx_s = Extend (BaseTy "S", gamma) and ctx_t = Extend (BaseTy "T", gamma) in
  let pi_s = Weaken (gamma, BaseTy "S") and pi_t = Weaken (gamma, BaseTy "T") in
  let ext_t = ExtendConTm (Var "t") and ext_t' = ExtendConTm (Var "t'") in
  (* Γ | S ⊢ t, t' : T,  Γ.S ⊢ w : Γ.T,  Γ ⊢ e : ·,  ε : e ⇝ e,
     Γ.S ⊢ y : Γ.S,  η : y ⇝ y *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("S", Type gamma);
      ("T", Type gamma);
      ("t", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t'", Term (gamma, BaseTy "S", BaseTy "T"));
      ("w", Substitution (ctx_s, ctx_t));
      ("e", Substitution (gamma, Nil));
      ("eps", SubstitutionReduction (Var "e", Var "e"));
      ("y", Substitution (ctx_s, ctx_s));
      ("eta", SubstitutionReduction (Var "y", Var "y"));
    ]
  in
  {
    title = "Wires: seams inside whiskered substitutions";
    signature = sgn;
    tests =
    [
      accept "(Γ.t · π_T) ◁ ε ≡ π_S ◁ ε"
        (SubstitutionReductionEquality (LeftWhisker (Compose (ext_t, pi_t), Var "eps"), LeftWhisker (pi_s, Var "eps")));
      accept "(Γ.t · π_T) ◁ ε ≡ (Γ.t' · π_T) ◁ ε"
        (SubstitutionReductionEquality
           (LeftWhisker (Compose (ext_t, pi_t), Var "eps"), LeftWhisker (Compose (ext_t', pi_t), Var "eps")));
      accept "η ▷ (Γ.t · π_T) ≡ η ▷ π_S"
        (SubstitutionReductionEquality (RightWhisker (Var "eta", Compose (ext_t, pi_t)), RightWhisker (Var "eta", pi_s)));
      (* the cut between the two must match after cancellation *)
      accept "η ▷ (Γ.t · π_T) • η ▷ π_S composes"
        (SubstitutionReduction (Compose (RightWhisker (Var "eta", Compose (ext_t, pi_t)), RightWhisker (Var "eta", pi_s))));
      accept "(w · π_T · 1) ◁ ε ≡ (w · π_T) ◁ ε"
        (SubstitutionReductionEquality
           (LeftWhisker (Compose (Compose (Var "w", pi_t), Id gamma), Var "eps"), LeftWhisker (Compose (Var "w", pi_t), Var "eps")));
    ];
  }

(* ------------------------------------------------------------------ *)
(* Map wires in term-reduction diagrams                                *)
(*                                                                     *)
(* map-comp merges adjacent map wires in a 1-cell, but whiskering      *)
(* (concat) and rew-red (slide) put maps next to each other inside a   *)
(* diagram without merging them.                                       *)
(* ------------------------------------------------------------------ *)

let maps =
  let gamma = Extend (BaseTy "A", Nil) in
  let delta = Extend (BaseTy "B", gamma) in
  (* Δ ⊢ s, s', s'' : Γ,  ρ : s ⇝ s',  τ : s' ⇝ s'',
     Γ | S ⊢ t, t', t'' : T,  red : t ⇝ t',  red2 : t' ⇝ t'',
     Δ | S[s'] ⊢ k : T[s''],  θ : map S τ · t'[s''] ⇝ k,  θ' : k ⇝ map S τ · t'[s''] *)
  let sgn =
    Signature.[
      ("A", Type Nil);
      ("B", Type gamma);
      ("S", Type gamma);
      ("T", Type gamma);
      ("s", Substitution (delta, gamma));
      ("s'", Substitution (delta, gamma));
      ("s''", Substitution (delta, gamma));
      ("rho", SubstitutionReduction (Var "s", Var "s'"));
      ("tau", SubstitutionReduction (Var "s'", Var "s''"));
      ("t", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t'", Term (gamma, BaseTy "S", BaseTy "T"));
      ("t''", Term (gamma, BaseTy "S", BaseTy "T"));
      ("red", TermReduction (Var "t", Var "t'"));
      ("red2", TermReduction (Var "t'", Var "t''"));
      ("k", Term (delta, SubTy (BaseTy "S", Var "s'"), SubTy (BaseTy "T", Var "s''")));
      ("theta", TermReduction (Compose (Map (BaseTy "S", Var "tau"), SubTm (Var "t'", Var "s''")), Var "k"));
      ("theta'", TermReduction (Var "k", Compose (Map (BaseTy "S", Var "tau"), SubTm (Var "t'", Var "s''"))));
    ]
  in
  let map_s x : term = Map (BaseTy "S", Var x) in
  let map_t x : term = Map (BaseTy "T", Var x) in
  {
    title = "Wires: maps in term-reduction diagrams";
    signature = sgn;
    tests =
    [
      (* two map wires that no node touches are one wire *)
      accept "map S ρ ◁ (map S τ ◁ red[s'']) ≡ (map S ρ · map S τ) ◁ red[s'']"
        (TermReductionEquality
           ( LeftWhisker (map_s "rho", LeftWhisker (map_s "tau", SubRed (Var "red", Var "s''"))),
             LeftWhisker (Compose (map_s "rho", map_s "tau"), SubRed (Var "red", Var "s''")) ));
      accept "map S ρ ◁ (red[s'] ▷ map T τ) ≡ (map S ρ · map S τ) ◁ red[s'']"
        (TermReductionEquality
           ( LeftWhisker (map_s "rho", RightWhisker (SubRed (Var "red", Var "s'"), map_t "tau")),
             LeftWhisker (Compose (map_s "rho", map_s "tau"), SubRed (Var "red", Var "s''")) ));
      (* vertical composition across a cut where the words differ by map-comp:
         ∂⁺ of the first is map S ρ · map S τ · t'[s''] (two wires), ∂⁻ of the
         second is map S (ρ • τ) · t'[s''] (one wire), so the second's slices
         must be realigned before they are appended. Both sides keep the maps
         unmerged in the source, so only the alignment is tested. *)
      accept "(map S ρ ◁ map S τ ◁ red[s'']) • ((map S ρ · map S τ) ◁ red2[s'']) ≡ map S ρ ◁ map S τ ◁ (red • red2)[s'']"
        (TermReductionEquality
           ( Compose
               ( LeftWhisker (map_s "rho", LeftWhisker (map_s "tau", SubRed (Var "red", Var "s''"))),
                 LeftWhisker (Compose (map_s "rho", map_s "tau"), SubRed (Var "red2", Var "s''")) ),
             LeftWhisker (map_s "rho", LeftWhisker (map_s "tau", SubRed (Compose (Var "red", Var "red2"), Var "s''"))) ));
      (* a cut where one side has map S (ρ • τ) and the other map S ρ · map S τ,
         which cannot merge there because θ takes map S τ. The upper side's
         wire is expanded at its producer (the domain). *)
      accept "(map S ρ ◁ map S τ ◁ red[s'']) • (map S ρ ◁ θ) ≡ map S ρ ◁ ((map S τ ◁ red[s'']) • θ) (single map above the cut)"
        (TermReductionEquality
           ( Compose
               ( LeftWhisker (map_s "rho", LeftWhisker (map_s "tau", SubRed (Var "red", Var "s''"))),
                 LeftWhisker (map_s "rho", Var "theta") ),
             LeftWhisker (map_s "rho", Compose (LeftWhisker (map_s "tau", SubRed (Var "red", Var "s''")), Var "theta")) ));
      (* the mirror: θ' makes map S τ next to map S ρ above the cut; below, the
         two maps are one wire, expanded where it goes (the codomain). *)
      accept "(map S ρ ◁ θ') • ((map S ρ · map S τ) ◁ red2[s'']) ≡ map S ρ ◁ (θ' • (map S τ ◁ red2[s''])) (single map below the cut)"
        (TermReductionEquality
           ( Compose
               ( LeftWhisker (map_s "rho", Var "theta'"),
                 LeftWhisker (Compose (map_s "rho", map_s "tau"), SubRed (Var "red2", Var "s''")) ),
             LeftWhisker (map_s "rho", Compose (Var "theta'", LeftWhisker (map_s "tau", SubRed (Var "red2", Var "s''")))) ));
    ];
  }

let suites = [ seams; maps ]
