open Errors
open Normal
open Syntax
open Signature

type substitution_boundary = {
    domain: context;
    codomain: context;
}

type substitution_reduction_boundary = {
    domain: substitution;
    codomain: substitution;

    parallel: substitution_boundary;
}

type term_boundary = {
    context: context;
    domain: ty;
    codomain: ty;
}

type term_reduction_boundary = {
    context: context;
    domain: term;
    codomain: term;

    parallel: term_boundary;
}

type checker_result =
 | Success 
 | Failure of type_error

let rec check_context (sgn: checked_signature) : context -> unit = function
  | Nil -> ()
  | Extend (ty, rest) ->
    check_context sgn rest;
    assert_context_equality sgn (check_ty sgn ty) rest

(* Returns the context the type lives in *)
and check_ty (sgn: checked_signature) : ty -> context = function
  | BaseTy x -> lookup_type sgn x
  | SubTy (ty, sub) ->
    let boundary = check_substitution sgn sub in

    assert_context_equality sgn (check_ty sgn ty) boundary.codomain;
    boundary.domain

and assert_ty_equality (sgn: checked_signature) (ty1: ty) (ty2: ty) : unit =
  let nf_ty1 = normalize_ty sgn ty1 in
  let nf_ty2 = normalize_ty sgn ty2 in

  if nf_ty1 <> nf_ty2 then
    raise_check_error (TermMismatch {
        location = Some "In type equality check";
      })

and assert_context_equality (sgn: checked_signature) (ctx1: context) (ctx2: context) : unit =
  let nf_ctx1 = normalize_context sgn ctx1 in
  let nf_ctx2 = normalize_context sgn ctx2 in
  
  if nf_ctx1 <> nf_ctx2 then
    raise_check_error (ContextMismatch {
        location = Some "In context equality check";
      })

and assert_substitution_equality (sgn: checked_signature) (sub1: substitution) (sub2: substitution) : unit =
  let nf_sub1 = normalize_substitution sgn sub1 in
  let nf_sub2 = normalize_substitution sgn sub2 in
  
  if nf_sub1 <> nf_sub2 then
    raise_check_error (SubstitutionMismatch {
      location = Some "In substitution equality check";
    })

and assert_term_equality (sgn: checked_signature) (tm1: term) (tm2: term) : unit =
  let nf_tm1 = normalize_term sgn tm1 in
  let nf_tm2 = normalize_term sgn tm2 in
  
  if nf_tm1 <> nf_tm2 then
    raise_check_error (TermMismatch {
      location = Some "In term equality check";
    })

and assert_substitution_reduction_equality (sgn: checked_signature) (red1: substitution_reduction) (red2: substitution_reduction) : unit = 
  let nf_red1 = normalize_substitution_reduction sgn red1 in
  let nf_red2 = normalize_substitution_reduction sgn red2 in
  
  if nf_red1 <> nf_red2 then
    raise_check_error (SubstitutionReductionMismatch {
      location = Some "In substitution reduction equality check"
    })

and assert_term_reduction_equality (sgn: checked_signature) (red1: term_reduction ) (red2: term_reduction ) : unit = 
  let nf_red1 = normalize_term_reduction sgn red1 in
  let nf_red2 = normalize_term_reduction sgn red2 in
  
  if nf_red1 <> nf_red2 then
    raise_check_error (TermReductionMismatch {
      location = Some "In term reduction equality check"
    })

and check_substitution (sgn: checked_signature) : substitution -> substitution_boundary = function
  | Id ctx -> 
    check_context sgn ctx;
    { domain = ctx; codomain = ctx; }
  | Var name ->
    let (domain, codomain) = lookup_substitution sgn name in
    { domain; codomain }
  | Compose (sub1, sub2) ->
    let boundary1 = check_substitution sgn sub1 in
    let boundary2 = check_substitution sgn sub2 in
    
    assert_context_equality sgn boundary1.codomain boundary2.domain;

    { domain = boundary1.domain; codomain = boundary2.codomain }
  | Weaken (ctx, ty) ->
    check_context sgn ctx;
    assert_context_equality sgn (check_ty sgn ty) ctx;
    { domain = Extend (ty, ctx); codomain = ctx }
  | ExtendConTm t ->
    let boundary = check_term sgn t in
    { domain = Extend (boundary.domain, boundary.context); codomain = Extend (boundary.codomain, boundary.context) }

and check_substitution_reduction (sgn: checked_signature) : substitution_reduction -> substitution_reduction_boundary = function
  | Id sub -> 
      let boundary_sub = check_substitution sgn sub in
      { domain = sub; codomain = sub; parallel = boundary_sub }
  | Var name ->
      let (sub1, sub2) = lookup_substitution_reduction sgn name in
      { domain = sub1; codomain = sub2; parallel = check_substitution sgn sub1 }

  | Compose (red1, red2) ->
      let boundary1 = check_substitution_reduction sgn red1 in
      let boundary2 = check_substitution_reduction sgn red2 in

      assert_substitution_equality sgn boundary1.codomain boundary2.domain;
      
      { domain = boundary1.domain; codomain = boundary2.codomain; parallel = boundary1.parallel  }

  | LeftWhisker (sub, red) ->
      let boundary_sub = check_substitution sgn sub in
      let boundary_red = check_substitution_reduction sgn red in

      assert_context_equality sgn boundary_sub.codomain boundary_red.parallel.domain;

      { domain = Compose (sub, boundary_red.domain); codomain = Compose (sub, boundary_red.codomain); parallel = {domain = boundary_sub.domain; codomain = boundary_red.parallel.codomain; } }

  | RightWhisker (red, sub) ->
      let boundary_red = check_substitution_reduction sgn red in
      let boundary_sub = check_substitution sgn sub in

      assert_context_equality sgn boundary_red.parallel.codomain boundary_sub.domain;

      { domain = Compose (boundary_red.domain, sub); codomain = Compose (boundary_red.codomain, sub); parallel = {domain = boundary_red.parallel.domain; codomain = boundary_sub.codomain } }

  | ExtendConRed red ->
      let boundary_red = check_term_reduction sgn red in

      { domain = ExtendConTm boundary_red.domain; codomain = ExtendConTm boundary_red.codomain; parallel = {domain = Extend (boundary_red.parallel.domain, boundary_red.context); codomain = Extend (boundary_red.parallel.codomain, boundary_red.context) } }

and check_term (sgn: checked_signature) : term -> term_boundary = function
  | Id (ctx, ty) ->
      check_context sgn ctx;
      assert_context_equality sgn (check_ty sgn ty) ctx;
      {
        context = ctx;
        domain = ty;
        codomain = ty;
      }

  | Var name ->
      let (ctx, ty1, ty2) = lookup_term sgn name in
      {
        context = ctx;
        domain = ty1;
        codomain = ty2;
      }

  | Compose (tm1, tm2) ->
      let boundary1 = check_term sgn tm1 in
      let boundary2 = check_term sgn tm2 in

      assert_ty_equality sgn boundary1.codomain boundary2.domain;
      assert_context_equality sgn boundary1.context boundary2.context;

      {
        context = boundary1.context;
        domain = boundary1.domain;
        codomain = boundary2.codomain;
      }
  | SubTm (tm, sub) ->
      let boundary_tm = check_term sgn tm in
      let boundary_sub = check_substitution sgn sub in

      assert_context_equality sgn boundary_tm.context boundary_sub.codomain;

      {
        context = boundary_sub.domain;
        domain = SubTy (boundary_tm.domain, sub);
        codomain = SubTy (boundary_tm.codomain, sub);
      }

  | Map (ty, red) ->
    let boundary_red = check_substitution_reduction sgn red in
    assert_context_equality sgn (check_ty sgn ty) boundary_red.parallel.codomain;

    {
      context = boundary_red.parallel.domain;
      domain = SubTy (ty, boundary_red.domain);
      codomain = SubTy (ty, boundary_red.codomain);
    }

and check_term_reduction (sgn: checked_signature) : term_reduction -> term_reduction_boundary = function
  | Id tm ->
      let boundary_tm = check_term sgn tm in
      { context = boundary_tm.context; domain = tm; codomain = tm; parallel = boundary_tm }
  
  | Var name ->
      let (tm1, tm2) = lookup_term_reduction sgn name in
      let boundary_tm1 = check_term sgn tm1 in
      { context = boundary_tm1.context; domain = tm1; codomain = tm2; parallel = boundary_tm1 }
 
  | Compose (red1, red2) ->
      let boundary1 = check_term_reduction sgn red1 in
      let boundary2 = check_term_reduction sgn red2 in

      assert_context_equality sgn boundary1.context boundary2.context;
      assert_term_equality sgn boundary1.codomain boundary2.domain;

      { context = boundary1.context; domain = boundary1.domain; codomain = boundary2.codomain; parallel = boundary1.parallel }

  | LeftWhisker (tm, red) ->
      let boundary_tm = check_term sgn tm in
      let boundary_red = check_term_reduction sgn red in

      assert_context_equality sgn boundary_tm.context boundary_red.context;
      assert_ty_equality sgn boundary_tm.codomain boundary_red.parallel.domain;

      { 
        context = boundary_red.context;
        domain = Compose (tm, boundary_red.domain); 
        codomain = Compose (tm, boundary_red.codomain);
        parallel = { 
          context = boundary_red.context; 
          domain = boundary_tm.domain; 
          codomain = boundary_red.parallel.codomain 
        }  
      }

  | RightWhisker (red, tm) ->
      let boundary_red = check_term_reduction sgn red in
      let boundary_tm = check_term sgn tm in

      assert_context_equality sgn boundary_red.context boundary_tm.context;
      assert_ty_equality sgn boundary_red.parallel.codomain boundary_tm.domain;

      { 
        context = boundary_red.context; 
        domain = Compose (boundary_red.domain, tm); 
        codomain = Compose (boundary_red.codomain, tm);
        parallel = { context = boundary_red.context; domain = boundary_red.parallel.domain; codomain = boundary_tm.codomain }  
      }

  | SubRed (red, sub) ->
      let boundary_red = check_term_reduction sgn red in
      let boundary_sub = check_substitution sgn sub in

      assert_context_equality sgn boundary_sub.codomain boundary_red.context;

      {
        context = boundary_sub.domain;
        domain    = SubTm (boundary_red.domain, sub);
        codomain  = SubTm (boundary_red.codomain, sub);
        parallel   = { 
          context = boundary_sub.domain; 
          domain = SubTy (boundary_red.parallel.domain, sub); 
          codomain = SubTy (boundary_red.parallel.codomain, sub) }
      }

and check_judgement (sgn: checked_signature) : judgement -> unit = function
  | Context ctx -> check_context sgn ctx
  | Substitution sub -> check_substitution sgn sub |> ignore
  | SubstitutionReduction red -> check_substitution_reduction sgn red |> ignore
  | SubstitutionReductionEquality (red1, red2) ->
    let _ = check_substitution_reduction sgn red1 in
    let _ = check_substitution_reduction sgn red2 in

    assert_substitution_reduction_equality sgn red1 red2
  | Type (ctx, t) ->
      check_context sgn ctx;
      assert_context_equality sgn (check_ty sgn t) ctx

  | Term term -> check_term sgn term |> ignore
  | TermReduction red -> check_term_reduction sgn red |> ignore
  | TermReductionEquality (red1, red2) ->
    let _ = check_term_reduction sgn red1 in
    let _ = check_term_reduction sgn red2 in

    assert_term_reduction_equality sgn red1 red2
  
  | SubstitutionEquality (sub1, sub2) ->
    let _ = check_substitution sgn sub1 in
    let _ = check_substitution sgn sub2 in

    assert_substitution_equality sgn sub1 sub2
  
  | TermEquality (term1, term2) ->
    let _ = check_term sgn term1 in
    let _ = check_term sgn term2 in

    assert_term_equality sgn term1 term2

  | ContextEquality (ctx1, ctx2) ->
    let _ = check_context sgn ctx1 in
    let _ = check_context sgn ctx2 in

    assert_context_equality sgn ctx1 ctx2

  | TypeEquality (ctx, t1, t2) ->
    check_context sgn ctx;
    assert_context_equality sgn (check_ty sgn t1) ctx;
    assert_context_equality sgn (check_ty sgn t2) ctx;

    assert_ty_equality sgn t1 t2

(* Each declared boundary must be well formed under the earlier declarations. *)
and check_entry (sgn: checked_signature) : entry -> unit = function
  | Type ctx -> check_context sgn ctx
  | Substitution (domain, codomain) ->
    check_context sgn domain;
    check_context sgn codomain
  | SubstitutionReduction (sub1, sub2) ->
    let boundary1 = check_substitution sgn sub1 in
    let boundary2 = check_substitution sgn sub2 in

    assert_context_equality sgn boundary1.domain boundary2.domain;
    assert_context_equality sgn boundary1.codomain boundary2.codomain
  | Term (ctx, ty1, ty2) ->
    check_context sgn ctx;
    assert_context_equality sgn (check_ty sgn ty1) ctx;
    assert_context_equality sgn (check_ty sgn ty2) ctx
  | TermReduction (tm1, tm2) ->
    let boundary_tm1 = check_term sgn tm1 in
    let boundary_tm2 = check_term sgn tm2 in

    assert_context_equality sgn boundary_tm1.context boundary_tm2.context;
    assert_ty_equality sgn boundary_tm1.domain boundary_tm2.domain;
    assert_ty_equality sgn boundary_tm1.codomain boundary_tm2.codomain

(* Declarations are in order; each is checked under the ones before it.
   Connectivity is computed once, from the whole signature: while checking,
   the prefix's connectivity is a placeholder and must not be used. *)
and check_signature (sgn: signature) : checked_signature =
  let placeholder = { pi_in_reduction_boundary = false; representative = [] } in
  ignore (List.fold_left (fun (prefix: checked_signature) (name, entry) ->
    if mem prefix name then raise (CheckError (DuplicateDeclaration name));
    check_entry prefix entry;
    { prefix with entries = prefix.entries @ [ (name, entry) ] })
    { entries = []; connectivity = placeholder } sgn);
  let connectivity = connectivity_of sgn in
  (* decidable fragment: if nodes may read hidden terms, connectivity
     between them must be reachability over single generators *)
  (if connectivity.pi_in_reduction_boundary then
     match non_single_term_reduction sgn with
     | Some name -> raise (CheckError (OutsideDecidableFragment name))
     | None -> ());
  { entries = sgn; connectivity }

(* Checks the signature, then [j] under it. *)
and check (sgn: signature) (j: judgement) : checker_result =
  try (
    let checked = check_signature sgn in
    check_judgement checked j;
    Success
  ) with
  | CheckError err -> Failure err
