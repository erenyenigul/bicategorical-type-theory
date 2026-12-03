open Syntax
open Nf
open Subst
open Interchange
open Signature

(* X declared in Γ₀ is X[1_Γ₀]: the identity records Γ₀. *)
let rec normalize_ty (sgn: checked_signature) : ty -> nf_ty = function
  | BaseTy x -> NfBaseTy (x, identity_substitution (normalize_context sgn (lookup_type sgn x)))
  | SubTy (t, sub) ->  subst_nf_ty (normalize_ty sgn t) (normalize_substitution sgn sub)

and subst_nf_term_gen (sgn: checked_signature) (gen: nf_term_gen) (sub: nf_substitution) : nf_term_gen = 
  if is_id_substitution sub then gen
  else
    match gen.name with
    | Gen name ->
      { 
        name = gen.name; 
        context = sub.domain;
        sub = compose_nf_substitution sub gen.sub;
        domain = subst_nf_ty gen.domain sub; 
        codomain = subst_nf_ty gen.codomain sub; 
      }
    | RedMap (ty, red) -> (* map-lwhisker rule *)
      { 
        name = RedMap (ty, Comprehension.normalize sgn (lwhisker_nf_substitution_reduction sub red));
        context = sub.domain;
        sub = identity_substitution sub.domain;
        domain = subst_nf_ty gen.domain sub;
        codomain = subst_nf_ty gen.codomain sub;
      }

and subst_nf_term (sgn: checked_signature) (t: nf_term) (sub: nf_substitution) : nf_term = 
  if is_id_substitution sub then t
  else
  { 
    context = sub.domain; 
    domain = subst_nf_ty t.domain sub; 
    codomain = subst_nf_ty t.codomain sub; 
    gens = List.map (fun g -> subst_nf_term_gen sgn g sub) t.gens
  }

and subst_nf_term_reduction_gen (sgn: checked_signature) (gen: nf_term_reduction_gen) (sub: nf_substitution) : nf_term_reduction_gen = 
  if is_id_substitution sub then gen
  else
  { 
    name = gen.name; 
    sub = compose_nf_substitution sub gen.sub;
    domain = subst_nf_term sgn gen.domain sub; 
    codomain = subst_nf_term sgn gen.codomain sub; 
  }

and subst_nf_term_reduction_slice 
    (sgn: checked_signature)
    (slice: nf_term_reduction_slice) 
    (sub: nf_substitution) : nf_term_reduction_slice =
  (* offsets unchanged: each generator maps to one generator *)
  if is_id_substitution sub then slice
  else
  {
    offset = slice.offset;
    gen    = subst_nf_term_reduction_gen sgn slice.gen sub;
  }
and subst_nf_term_reduction (sgn: checked_signature) (red: nf_term_reduction) (sub: nf_substitution) : nf_term_reduction =
  if is_id_substitution sub then red
  else
  {
    domain = subst_nf_term sgn red.domain sub;
    slices = List.map (fun s -> subst_nf_term_reduction_slice sgn s sub) red.slices
  }

and compose_nf_term (sgn: checked_signature) (nf_term1: nf_term) (nf_term2: nf_term) : nf_term = 
  if is_id_term nf_term1 then nf_term2
  else if is_id_term nf_term2 then nf_term1
  else 
    (* map-comp rule *)
    let combine_maps (rev_left: nf_term_gen list) (right: nf_term_gen list) : nf_term_gen list =
      match rev_left, right with
      | ({ name = RedMap (ty, red); _ } as map) :: rev_left', 
        ({ name = RedMap (ty', red'); _ } as map') :: right' when ty = ty' ->
        List.rev_append rev_left' ({ map with
            name = RedMap (ty, compose_nf_substitution_reduction sgn red red');
            codomain = map'.codomain; 
          } :: right')
      | _ -> List.rev_append rev_left right
    in 
    { 
      context = nf_term1.context;
      domain = nf_term1.domain; 
      codomain = nf_term2.codomain;
      gens = combine_maps (List.rev nf_term1.gens) nf_term2.gens
    }

and normalize_term (sgn: checked_signature) : term -> nf_term = function
  | Id (ctx, ty) -> 
    let nf_ctx = normalize_context sgn ctx in
    let nf_ty = normalize_ty sgn ty in
    identity_term nf_ctx nf_ty

  | Var s ->
    let (ctx, ty1, ty2) = lookup_term sgn s in
    let nf_ctx = normalize_context sgn ctx in
    let nf_ty1 = normalize_ty sgn ty1 in
    let nf_ty2 = normalize_ty sgn ty2 in
    { 
      context = nf_ctx; 
      domain = nf_ty1; codomain = nf_ty2; 
      gens = [{
        name = Gen s; 
        sub = identity_substitution nf_ctx;
        context = nf_ctx; 
        domain = nf_ty1; codomain = nf_ty2 
      }] 
    }
  | Compose (t1, t2) ->
    let nf_term1 = normalize_term sgn t1 in
    let nf_term2 = normalize_term sgn t2 in
    
    compose_nf_term sgn nf_term1 nf_term2

  | SubTm (t, sub) ->
    let nf_t = normalize_term sgn t in
    let nf_sub = normalize_substitution sgn sub in
    subst_nf_term sgn nf_t nf_sub
  | Map (SubTy (ty, s), red) ->
    normalize_term sgn (Map (ty, RightWhisker (red, s))) (* map-rwhisker *) 
  | Map (ty, red) -> 
    let nf_ty = normalize_ty sgn ty in
    let nf_red = normalize_substitution_reduction sgn red in
    
    (* the diagram's words are raw; the types T[s], T[s'] need them cancelled *)
    let domain = subst_nf_ty nf_ty (cancel_nf_substitution nf_red.domain) in
    let codomain = subst_nf_ty nf_ty (cancel_nf_substitution (codomain_nf_substitution_reduction nf_red)) in

    if is_id_reduction nf_red then (* map-id rule *)
      identity_term nf_red.domain.domain domain
    else
      {
        context = nf_red.domain.domain;
        domain = domain;
        codomain = codomain;
        gens = [{
          name = RedMap (nf_ty, nf_red);
          sub = identity_substitution nf_red.domain.domain;
          context = nf_red.domain.domain;
          domain = domain;
          codomain = codomain;
        }]
      }

and normalize_context (sgn: checked_signature) (ctx: context) : nf_context = match ctx with
  | Nil -> []
  | Extend (t, ctx') -> (normalize_ty sgn t) :: normalize_context sgn ctx'

and extend_con_nf_term (nf_tm: nf_term) : nf_substitution = 
    {
      domain = (nf_tm.domain :: nf_tm.context);
      codomain = (nf_tm.codomain :: nf_tm.context);
      gens = List.map (fun nf_tm_gen : nf_substitution_gen -> 
        { 
          name = TermExt nf_tm_gen;
          domain = (nf_tm_gen.domain :: nf_tm.context); 
          codomain = (nf_tm_gen.codomain :: nf_tm.context) 
        }) nf_tm.gens
    }

and normalize_substitution ?(cancel = true) (sgn: checked_signature) (sub: substitution) : nf_substitution = match sub with
  | Id ctx -> 
    let nf_ctx = normalize_context sgn ctx in
    identity_substitution nf_ctx

  | Var s ->
    let (ctx1, ctx2) = lookup_substitution sgn s in
    let nf_ctx1 = normalize_context sgn ctx1 in
    let nf_ctx2 = normalize_context sgn ctx2 in
    { 
      domain = nf_ctx1; codomain = nf_ctx2; 
      gens = [
        { name = Gen s; domain = nf_ctx1; codomain = nf_ctx2; }
      ] 
    }

  | Compose (sub1, sub2) ->
    let nf_sub1 = normalize_substitution ~cancel sgn sub1 in
    let nf_sub2 = normalize_substitution ~cancel sgn sub2 in
    compose_nf_substitution ~cancel nf_sub1 nf_sub2

  | Weaken (ctx, ty) ->
    let nf_ctx = normalize_context sgn ctx in
    let nf_ty = normalize_ty sgn ty in
    let nf_ctx' = nf_ty :: nf_ctx in

    {
      domain = nf_ctx'; 
      codomain = nf_ctx; 
      gens = [
        { name = Pi ; domain = nf_ctx'; codomain = nf_ctx }
      ];
    }
  | ExtendConTm tm -> 
    let nf_tm = normalize_term sgn tm in
 
    extend_con_nf_term nf_tm

and compose_nf_substitution_reduction (sgn: checked_signature) (nf_red1 : nf_substitution_reduction) (nf_red2 : nf_substitution_reduction) =
  Comprehension.normalize sgn (Comprehension.compose nf_red1 nf_red2)

and lwhisker_nf_substitution_reduction (nf_sub : nf_substitution) (nf_red : nf_substitution_reduction) =
  let shift = List.length nf_sub.gens in
  { domain = compose_nf_substitution ~cancel:false nf_sub nf_red.domain;
    slices = List.map (fun (slice: nf_substitution_reduction_slice) ->
      { slice with offset = slice.offset + shift }) nf_red.slices }

(* Wires are raw words (~cancel:false), see compose_nf_substitution. *)
and diagram_of_substitution_reduction (sgn: checked_signature) : substitution_reduction -> nf_substitution_reduction = function
    | Id sub ->
      let nf_sub = normalize_substitution ~cancel:true sgn sub in

      identity_substitution_reduction nf_sub

    | Var s ->
      (**
       We can apply cancellation here. because var is a node, and
       if it has Ext * Pi as input, cancelling this to Pi doesn't make the 
       representation invalid. Var s is the sole user of the wires.
      *)
      let (sub1, sub2) = lookup_substitution_reduction sgn s in
      let nf_sub1 = normalize_substitution ~cancel:true sgn sub1 in
      let nf_sub2 = normalize_substitution ~cancel:true sgn sub2 in

      {
        domain = nf_sub1;
        slices = [{
          offset = 0;
          gen = {
            inputs = List.length nf_sub1.gens;
            codomain = nf_sub2;
            name = Gen s;
          }
        }]
      }

    | Compose (red1, red2) ->
      (* the words at the cut may differ by seams: aligned by expansion *)
      let nf_red1 = diagram_of_substitution_reduction sgn red1 in
      let nf_red2 = diagram_of_substitution_reduction sgn red2 in

      Comprehension.compose nf_red1 nf_red2

    | LeftWhisker (sub, red) ->
      (* s ◁ α: shift offsets by |s| *)
      let nf_red = diagram_of_substitution_reduction sgn red in
      let nf_sub = normalize_substitution ~cancel:false sgn sub in

      lwhisker_nf_substitution_reduction nf_sub nf_red

    | RightWhisker (red, sub) ->
      (* α ▷ s: offsets unchanged *)
      let nf_red = diagram_of_substitution_reduction sgn red in
      let nf_sub = normalize_substitution ~cancel:false sgn sub in

      {
        domain = compose_nf_substitution ~cancel:false nf_red.domain nf_sub;
        slices = nf_red.slices;
      }
    | ExtendConRed red ->
      let nf_red = normalize_term_reduction sgn red in

      {
        domain = extend_con_nf_term nf_red.domain;
        slices = List.map (
          fun (slice: nf_term_reduction_slice) : nf_substitution_reduction_slice ->
            {
              offset = slice.offset;
              gen = {
                name = RedExt slice.gen;
                (* one extension wire per term generator *)
                inputs = List.length slice.gen.domain.gens;
                codomain = extend_con_nf_term slice.gen.codomain;
              }
            }
        ) nf_red.slices
      }


and diagram_of_term_reduction (sgn: checked_signature) : term_reduction -> nf_term_reduction = function
  | Id term ->
    let nf_term = normalize_term sgn term in

    identity_term_reduction nf_term

  | Var s ->
    let (term1, term2) = lookup_term_reduction sgn s in
    let nf_term1 = normalize_term sgn term1 in
    let nf_term2 = normalize_term sgn term2 in

    {
        domain = nf_term1;
        slices = [{
          offset = 0;
          gen = {
            domain = nf_term1;
            codomain = nf_term2;
            sub = identity_substitution nf_term1.context;
            name = s;
          }
        }]
      }

  | Compose (red1, red2) -> 
    let nf_red1 = diagram_of_term_reduction sgn red1 in
    let nf_red2 = diagram_of_term_reduction sgn red2 in

    {
      domain = nf_red1.domain;
      slices = nf_red1.slices @ nf_red2.slices;
    }

  | LeftWhisker (term, red) ->
    (* t ◁ α: shift offsets by |t| *)
    let nf_term = normalize_term sgn term in
    let nf_red  = diagram_of_term_reduction sgn red in
    let shift = List.length nf_term.gens in

    {
      domain = compose_nf_term sgn nf_term nf_red.domain;
      slices = List.map (fun (slice: nf_term_reduction_slice) : nf_term_reduction_slice ->
        { slice with offset = slice.offset + shift }) nf_red.slices;
    }

  | RightWhisker (red, term) ->
    (* α ▷ t: offsets unchanged *)
    let nf_red = diagram_of_term_reduction sgn red in
    let nf_term = normalize_term sgn term in

    {
      domain = compose_nf_term sgn nf_red.domain nf_term;
      slices = nf_red.slices;
    }

  | SubRed (red, sub) ->
    let nf_red = diagram_of_term_reduction sgn red in
    let nf_sub = normalize_substitution sgn sub in

    subst_nf_term_reduction sgn nf_red nf_sub

(* Syntax → diagram → normal form modulo interchange and comprehension. *)
and normalize_substitution_reduction (sgn: checked_signature) (red : substitution_reduction) : nf_substitution_reduction =
  Comprehension.normalize sgn (diagram_of_substitution_reduction sgn red)

and normalize_term_reduction (sgn: checked_signature) (red : term_reduction) : nf_term_reduction =
  let d = diagram_of_term_reduction sgn red in
  { d with slices =
      interchange_normal_form
        ~arity:term_reduction_arity
        ~source_width:(List.length d.domain.gens)
        d.slices }
