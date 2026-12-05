(* 1-cells between types: words of term generators. *)

open Nf
open Signature

(* The declared t : S → T, under the identity of its context Γ. *)
let declared (name : string) (ctx : nf_context) (domain : nf_ty) (codomain : nf_ty) : nf_term_gen =
  { label = Gen { name; sub = identity_word ctx; decl_domain = domain; decl_codomain = codomain };
    domain; codomain }

(* map T α from normal forms; the identity term if α is one (map-id). *)
let map (ty : nf_ty) (red : nf_substitution_reduction) : nf_term =
  (* the diagram's words are raw; the types T[s], T[s'] need them cancelled *)
  let domain = Nf_substitution.(subst_ty ty (cancel red.domain)) in
  let codomain = Nf_substitution.(subst_ty ty (cancel (codomain_of_reduction red))) in
  if is_id_reduction red then identity_word domain
  else { domain; codomain; gens = [ { label = RedMap (ty, red); domain; codomain } ] }

(* Γ.t : Γ.S → Γ.T, one extension wire per generator of t. *)
let extend_con (tm : nf_term) : nf_substitution =
  {
    domain = tm.domain :: context_of_term tm;
    codomain = tm.codomain :: context_of_term tm;
    gens = List.map (fun (g : nf_term_gen) : nf_substitution_gen ->
      { label = TermExt g;
        domain = g.domain :: context_of_ty g.domain;
        codomain = g.codomain :: context_of_ty g.codomain }) tm.gens;
  }

(* ------------------------------------------------------------------ *)
(* Substitution *)

let subst_gen (conn : connectivity) (gen : nf_term_gen) (sub : nf_substitution) : nf_term_gen =
  if is_id_word sub then gen
  else
    let label =
      match gen.label with
      | Gen t -> Gen { t with sub = Nf_substitution.compose sub t.sub }
      | RedMap (ty, red) -> (* map-lwhisker *)
        RedMap (ty, Nf_substitution_reduction.normalize conn (lwhisker_reduction sub red))
    in
    { label;
      domain = Nf_substitution.subst_ty gen.domain sub;
      codomain = Nf_substitution.subst_ty gen.codomain sub }

let subst (conn : connectivity) (t : nf_term) (sub : nf_substitution) : nf_term =
  if is_id_word sub then t
  else
    { domain = Nf_substitution.subst_ty t.domain sub;
      codomain = Nf_substitution.subst_ty t.codomain sub;
      gens = List.map (fun g -> subst_gen conn g sub) t.gens }

(* ------------------------------------------------------------------ *)
(* Composition *)

(* rew-tm on t[s] · map T ρ, if s is the source of ρ and the declared
   t : S → T. Only when S is declared in Γ itself (S = X[1]): a map is never
   over a substituted type, and map X[u] ρ would need map-rwhisker on normal
   forms. *)
let rew_tm (conn : connectivity) (t_s : nf_term_gen) (ty_T : nf_ty) (rho : nf_substitution_reduction) :
    nf_term_gen list option =
  match t_s.label with
  | RedMap _ -> None
  | Gen t ->
    let s = Nf_substitution.cancel rho.domain in
    let s' = Nf_substitution.cancel (codomain_of_reduction rho) in
    let unsubstituted (NfBaseTy (_, u)) = is_id_word u in
    if t.sub = s && t.decl_codomain = ty_T && unsubstituted t.decl_domain then
      let t_decl = declared t.name (context_of_ty t.decl_domain) t.decl_domain t.decl_codomain in
      Some ((map t.decl_domain rho).gens @ [ subst_gen conn t_decl s' ])
    else None

(** map-comp and rew-tm on a word of term generators, until neither applies:
    map T ρ · map T τ  →  map T (ρ • τ)                                     (map-comp)
    t[s] · map T ρ     →  map S ρ · t[s']   (Γ ⊢ t : S → T, ρ : s ⇝ s' : Δ → Γ)   (rew-tm)
  Maps move left. In normal form a term is a declared t with one composed
  substitution and a map is over an unsubstituted type (map-rwhisker), so a
  composite u[m] needs no special case: its map is already map T_u (ρ ▷ m).
  Terminates: rew-tm removes a (term, map) pair, map-comp a generator. *)
let rec rewrite (conn : connectivity) (term : nf_term) : nf_term =
  let rec step : nf_term_gen list -> nf_term_gen list option = function
    | { label = RedMap (ty, rho); _ } :: { label = RedMap (ty', tau); _ } :: rest when ty = ty' ->
      let composed = Nf_substitution_reduction.(normalize conn (compose rho tau)) in
      Some ((map ty composed).gens @ rest)
    | ({ label = Gen _; _ } as t_s) :: ({ label = RedMap (ty_T, rho); _ } as m) :: rest -> (
      match rew_tm conn t_s ty_T rho with
      | Some swapped -> Some (swapped @ rest)
      | None -> Option.map (List.cons t_s) (step (m :: rest)))
    | g :: rest -> Option.map (List.cons g) (step rest)
    | [] -> None
  in
  match step term.gens with
  | Some gens -> rewrite conn { term with gens }
  | None -> term

let compose (conn : connectivity) (t1 : nf_term) (t2 : nf_term) : nf_term =
  rewrite conn (concat_word t1 t2)
