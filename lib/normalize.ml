(* Syntax → normal forms. The only part that recurses over raw syntax and
   looks names up in the signature; the rewriting is in lib/nf/. *)

open Syntax
open Nf.Data
open Signature

(* X declared in Γ₀ is X[1_Γ₀]: the identity records Γ₀. *)
let rec ty (sgn: checked_signature) : ty -> nf_ty = function
  | BaseTy x -> NfBaseTy (x, Nf.Diagram.identity_word (context sgn (lookup_type sgn x)))
  | SubTy (t, sub) -> Nf.Ty.subst (ty sgn t) (substitution sgn sub)

and context (sgn: checked_signature) : context -> nf_context = function
  | Nil -> []
  | Extend (t, ctx') -> ty sgn t :: context sgn ctx'

and term (sgn: checked_signature) : term -> nf_term = function
  | Id (_, typ) -> Nf.Diagram.identity_word (ty sgn typ)

  | Var s ->
    let (ctx, ty1, ty2) = lookup_term sgn s in
    let nf_ty1 = ty sgn ty1 in
    let nf_ty2 = ty sgn ty2 in
    { domain = nf_ty1; codomain = nf_ty2;
      gens = [ Nf.Term.instance s (Nf.Diagram.identity_word (context sgn ctx)) nf_ty1 nf_ty2 ] }

  | Compose (t1, t2) ->
    Nf.Term.compose sgn.connectivity (term sgn t1) (term sgn t2)

  | SubTm (t, sub) ->
    Nf.Term.subst sgn.connectivity (term sgn t) (substitution sgn sub)

  | Map (SubTy (typ, s), red) ->
    term sgn (Map (typ, RightWhisker (red, s))) (* map-rwhisker *)

  | Map (typ, red) ->
    Nf.Term.map (ty sgn typ) (substitution_reduction sgn red)

and substitution (sgn: checked_signature) : substitution -> nf_substitution = function
  | Id ctx -> Nf.Diagram.identity_word (context sgn ctx)

  | Var s ->
    let (ctx1, ctx2) = lookup_substitution sgn s in
    let nf_ctx1 = context sgn ctx1 in
    let nf_ctx2 = context sgn ctx2 in
    { domain = nf_ctx1; codomain = nf_ctx2;
      gens = [ { label = Gen s; domain = nf_ctx1; codomain = nf_ctx2 } ] }

  | Compose (sub1, sub2) ->
    Nf.Substitution.compose (substitution sgn sub1) (substitution sgn sub2)

  | Weaken (ctx, typ) ->
    let nf_ctx = context sgn ctx in
    let nf_ctx' = ty sgn typ :: nf_ctx in
    { domain = nf_ctx'; codomain = nf_ctx;
      gens = [ { label = Pi; domain = nf_ctx'; codomain = nf_ctx } ] }

  | ExtendConTm tm -> Nf.Term.extend_con (term sgn tm)

and diagram_of_substitution_reduction (sgn: checked_signature) : substitution_reduction -> nf_substitution_reduction = function
  | Id sub -> Nf.Diagram.identity (substitution sgn sub)

  | Var s ->
    (* We can apply cancellation here: var is a node, and if it has Ext · Pi
       as input, cancelling this to Pi doesn't make the representation
       invalid. Var s is the sole user of the wires. *)
    let (sub1, sub2) = lookup_substitution_reduction sgn s in
    let nf_sub1 = substitution sgn sub1 in
    let nf_sub2 = substitution sgn sub2 in
    { domain = nf_sub1;
      slices = [ { offset = 0; inputs = List.length nf_sub1.gens; codomain = nf_sub2; label = Gen s } ] }

  | Compose (red1, red2) ->
    (* the words at the cut may differ by seams: aligned by expansion *)
    Nf.Substitution_reduction.compose
      (diagram_of_substitution_reduction sgn red1)
      (diagram_of_substitution_reduction sgn red2)

  | LeftWhisker (sub, red) ->
    Nf.Diagram.lwhisker (substitution sgn sub) (diagram_of_substitution_reduction sgn red)

  | RightWhisker (red, sub) ->
    Nf.Diagram.rwhisker (diagram_of_substitution_reduction sgn red) (substitution sgn sub)

  | ExtendConRed red -> Nf.Term_reduction.extend_con (term_reduction sgn red)

and diagram_of_term_reduction (sgn: checked_signature) : term_reduction -> nf_term_reduction = function
  | Id tm -> Nf.Diagram.identity (term sgn tm)

  | Var s ->
    let (term1, term2) = lookup_term_reduction sgn s in
    let nf_term1 = term sgn term1 in
    let nf_term2 = term sgn term2 in
    { domain = nf_term1;
      slices = [ { offset = 0; inputs = List.length nf_term1.gens; codomain = nf_term2;
                   label = { name = s; sub = Nf.Diagram.identity_word (Nf.Term.context nf_term1);
                             decl_codomain = nf_term2 } } ] }

  | Compose (red1, red2) ->
    Nf.Term_reduction.compose sgn.connectivity
      (diagram_of_term_reduction sgn red1) (diagram_of_term_reduction sgn red2)

  | LeftWhisker (tm, red) ->
    Nf.Diagram.lwhisker (term sgn tm) (diagram_of_term_reduction sgn red)

  | RightWhisker (red, tm) ->
    Nf.Diagram.rwhisker (diagram_of_term_reduction sgn red) (term sgn tm)

  | SubRed (red, sub) ->
    Nf.Term_reduction.subst sgn.connectivity
      (diagram_of_term_reduction sgn red) (substitution sgn sub)

(* Syntax → diagram → normal form. *)
and substitution_reduction (sgn: checked_signature) (red : substitution_reduction) : nf_substitution_reduction =
  Nf.Substitution_reduction.normalize sgn.connectivity (diagram_of_substitution_reduction sgn red)

and term_reduction (sgn: checked_signature) (red : term_reduction) : nf_term_reduction =
  Nf.Term_reduction.normalize sgn.connectivity (diagram_of_term_reduction sgn red)
