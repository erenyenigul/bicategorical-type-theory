open Syntax
open Nf
open Subst
open Interchange
open Signature
open Option_syntax

(* X declared in Γ₀ is X[1_Γ₀]: the identity records Γ₀. *)
let rec normalize_ty (sgn: checked_signature) : ty -> nf_ty = function
  | BaseTy x -> NfBaseTy (x, identity_substitution (normalize_context sgn (lookup_type sgn x)))
  | SubTy (t, sub) ->  subst_nf_ty (normalize_ty sgn t) (normalize_substitution sgn sub)

and subst_nf_term_gen (sgn: checked_signature) (gen: nf_term_gen) (sub: nf_substitution) : nf_term_gen = 
  if is_id_substitution sub then gen
  else
    match gen.label with
    | Gen (n, gen_sub) ->
      { 
        label = Gen (n, compose_nf_substitution sub gen_sub);
        domain = subst_nf_ty gen.domain sub; 
        codomain = subst_nf_ty gen.codomain sub; 
      }
    | RedMap (ty, red) -> (* map-lwhisker rule *)
      { 
        label = RedMap (ty, Comprehension.normalize sgn (lwhisker_nf_substitution_reduction sub red));
        domain = subst_nf_ty gen.domain sub;
        codomain = subst_nf_ty gen.codomain sub;
      }

and subst_nf_term (sgn: checked_signature) (t: nf_term) (sub: nf_substitution) : nf_term = 
  if is_id_substitution sub then t
  else
  { 
    domain = subst_nf_ty t.domain sub; 
    codomain = subst_nf_ty t.codomain sub; 
    gens = List.map (fun g -> subst_nf_term_gen sgn g sub) t.gens
  }

and subst_nf_term_reduction_slice 
    (sgn: checked_signature)
    (slice: nf_term_reduction_slice) 
    (sub: nf_substitution) : nf_term_reduction_slice =
  (* offsets unchanged: each generator maps to one generator *)
  if is_id_substitution sub then slice
  else
  {
    slice with   
    label = {
      name = slice.label.name;
      sub = compose_nf_substitution sub slice.label.sub;
    };
    codomain = subst_nf_term sgn slice.codomain sub; 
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
    {
      domain = nf_term1.domain;
      codomain = nf_term2.codomain;
      gens = normalize_term_word sgn (nf_term1.gens @ nf_term2.gens)
    }

(** map-comp and rew-tm on a word of term generators, until neither applies:
    map T ρ · map T τ  →  map T (ρ • τ)                                     (map-comp)
    t[s] · map T ρ     →  map S ρ · t[s']   (Γ ⊢ t : S → T, ρ : s ⇝ s' : Δ → Γ)   (rew-tm)
  Maps move left. In normal form a term is a declared t with one composed
  substitution and a map is over an unsubstituted type (map-rwhisker), so a
  composite u[m] needs no special case: its map is already map T_u (ρ ▷ m).
  Terminates: rew-tm removes a (term, map) pair, map-comp a generator. *)
and normalize_term_word (sgn: checked_signature) (gens: nf_term_gen list) : nf_term_gen list =
  let rec step : nf_term_gen list -> nf_term_gen list option = function
    | { label = RedMap (ty, rho); _ } :: { label = RedMap (ty', tau); _ } :: rest when ty = ty' ->
      Some ((map_nf_term ty (compose_nf_substitution_reduction sgn rho tau)).gens @ rest)
    | ({ label = Gen (t, t_sub); _ } as t_s) :: ({ label = RedMap (ty_T, rho); _ } as map) :: rest -> (
      match rew_tm sgn t t_sub ty_T rho with
      | Some swapped -> Some (swapped @ rest)
      | None -> Option.map (List.cons t_s) (step (map :: rest)))
    | g :: rest -> Option.map (List.cons g) (step rest)
    | [] -> None
  in
  match step gens with
  | Some gens -> normalize_term_word sgn gens
  | None -> gens

(* rew-tm on t[s] · map T ρ, if [t_s] is t[s] with s the source of ρ and the
   declared t : S → T. Only when S is declared in Γ itself (S = X[1]): a map
   is never over a substituted type, and map X[u] ρ would need map-rwhisker
   on normal forms. *)
and rew_tm (sgn: checked_signature) (t: string) (t_sub: nf_substitution) (ty_T: nf_ty) (rho: nf_substitution_reduction) :
    nf_term_gen list option =
  let t_decl = List.hd (normalize_term sgn (Var t : term)).gens in   (* t : S → T, sub = 1 *)
  let s = cancel_nf_substitution rho.domain in
  let s' = cancel_nf_substitution (codomain_nf_substitution_reduction rho) in
  let unsubstituted (NfBaseTy (_, u)) = is_id_substitution u in
  if t_sub = s && t_decl.codomain = ty_T && unsubstituted t_decl.domain then
    Some ((map_nf_term t_decl.domain rho).gens @ [ subst_nf_term_gen sgn t_decl s' ])
  else None

and normalize_term (sgn: checked_signature) : term -> nf_term = function
  | Id (ctx, ty) -> 
    let nf_ty = normalize_ty sgn ty in
    identity_term nf_ty

  | Var s ->
    let (ctx, ty1, ty2) = lookup_term sgn s in
    let nf_ctx = normalize_context sgn ctx in
    let nf_ty1 = normalize_ty sgn ty1 in
    let nf_ty2 = normalize_ty sgn ty2 in
    { 
      domain = nf_ty1; codomain = nf_ty2; 
      gens = [{
        label = Gen (s , identity_substitution nf_ctx); 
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
    map_nf_term (normalize_ty sgn ty) (normalize_substitution_reduction sgn red)

(* map T α from normal forms; the identity term if α is one (map-id). *)
and map_nf_term (nf_ty: nf_ty) (nf_red: nf_substitution_reduction) : nf_term =
  (* the diagram's words are raw; the types T[s], T[s'] need them cancelled *)
  let domain = subst_nf_ty nf_ty (cancel_nf_substitution nf_red.domain) in
  let codomain = subst_nf_ty nf_ty (cancel_nf_substitution (codomain_nf_substitution_reduction nf_red)) in
  if is_id_reduction nf_red then identity_term domain
  else
    {
      domain;
      codomain;
      gens = [{
        label = RedMap (nf_ty, nf_red);
        domain;
        codomain;
      }]
    }

and normalize_context (sgn: checked_signature) (ctx: context) : nf_context = match ctx with
  | Nil -> []
  | Extend (t, ctx') -> (normalize_ty sgn t) :: normalize_context sgn ctx'

and extend_con_nf_term (nf_tm: nf_term) : nf_substitution = 
    {
      domain = (nf_tm.domain :: context_of_term nf_tm);
      codomain = (nf_tm.codomain :: context_of_term nf_tm);
      gens = List.map (fun (nf_tm_gen: nf_term_gen) : nf_substitution_gen -> 
        { 
          label = TermExt nf_tm_gen;
          domain = (nf_tm_gen.domain :: context_of_ty nf_tm_gen.domain); 
          codomain = (nf_tm_gen.codomain :: context_of_ty nf_tm_gen.codomain) 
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
        { label = Gen s; domain = nf_ctx1; codomain = nf_ctx2; }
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
        { label = Pi ; domain = nf_ctx'; codomain = nf_ctx }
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
          inputs = List.length nf_sub1.gens;
          codomain = nf_sub2;
          label = Gen s;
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
              label = RedExt slice.label;
              (* one extension wire per term generator *)
              inputs = slice.inputs;
              codomain = extend_con_nf_term slice.codomain;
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
          inputs = List.length nf_term1.gens;
          codomain = nf_term2;
          label = {
           sub = identity_substitution (context_of_term nf_term1);
            name = s;
          };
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
      domain = concat_nf_term nf_term nf_red.domain;
      slices = List.map (fun (slice: nf_term_reduction_slice) : nf_term_reduction_slice ->
        { slice with offset = slice.offset + shift }) nf_red.slices;
    }

  | RightWhisker (red, term) ->
    (* α ▷ t: offsets unchanged *)
    let nf_red = diagram_of_term_reduction sgn red in
    let nf_term = normalize_term sgn term in

    {
      domain = concat_nf_term nf_red.domain nf_term;
      slices = nf_red.slices;
    }

  | SubRed (red, sub) ->
    let nf_red = diagram_of_term_reduction sgn red in
    let nf_sub = normalize_substitution sgn sub in

    subst_nf_term_reduction sgn nf_red nf_sub

(* The wires of a whiskered diagram are the two words side by side. Unlike
   compose_nf_term, no rewriting: the slices' offsets count these wires. *)
and concat_nf_term (nf_term1: nf_term) (nf_term2: nf_term) : nf_term =
  { nf_term1 with codomain = nf_term2.codomain; gens = nf_term1.gens @ nf_term2.gens }

(** rew-red on a term reduction diagram, until it no longer applies:
    τ[s] ▷ map T ρ  ≡  map S ρ ◁ τ[s']     (Γ ⊢ τ : t ⇝ t', ρ : s ⇝ s' : Δ → Γ)
  A map wire of the domain that no node touches passes the block to its
  left: the wire t[s] right before it, and every node below that only takes
  wires coming from it. The map then becomes map S ρ (rew-tm on the wire),
  and the block's nodes go from s to s' and shift right by one. *)
and slide_maps (sgn: checked_signature) (d: nf_term_reduction) : nf_term_reduction =
  failwith "always be compiling"
  
(* The block left of a map wire: start from the domain wire at [start], right
   before the map, and follow it down. Returns the indices of the slices that
   only take wires of the block. [None] if a slice takes block wires and others,
   or touches the map wire. *)
and map_block (slices: nf_term_reduction_slice list) (start: int) : int list option =
  (* [start, start + len) is the block at the current level; the map is at start + len *)
  let rec go idx start len = function
    | [] -> Some []
    | s :: lower ->
      let ins, outs = arity s in
      if s.offset + ins < start then go (idx + 1) start len lower
      else if s.offset + ins > start + len then go (idx + 1) start len lower
      else if start <= s.offset && s.offset + ins < start + len then 
        let+ rest = go (idx + 1) start (len + outs - ins) lower in
        idx :: rest
      else
        None
  in go 0 start 1 slices

(* Syntax → diagram → normal form modulo interchange and comprehension. *)
and normalize_substitution_reduction (sgn: checked_signature) (red : substitution_reduction) : nf_substitution_reduction =
  Comprehension.normalize sgn (diagram_of_substitution_reduction sgn red)

and normalize_term_reduction (sgn: checked_signature) (red : term_reduction) : nf_term_reduction =
  let d = slide_maps sgn (diagram_of_term_reduction sgn red) in
  Interchange.normalize d
