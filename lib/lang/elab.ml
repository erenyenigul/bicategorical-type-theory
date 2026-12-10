(* From surface expressions to the checker's syntax. A name's sort comes
   from its declaration (or its macro's value), and every operator picks
   its constructor from the sorts of its operands. *)

open Syntax

exception Error of string

let error fmt = Printf.ksprintf (fun msg -> raise (Error msg)) fmt

(* An elaborated expression, tagged with its sort. *)
type value =
  | VCtx of context
  | VTy of ty
  | VSub of substitution
  | VSubRed of substitution_reduction
  | VTm of term
  | VTmRed of term_reduction

let sort = function
  | VCtx _ -> "context"
  | VTy _ -> "type"
  | VSub _ -> "substitution"
  | VSubRed _ -> "substitution reduction"
  | VTm _ -> "term"
  | VTmRed _ -> "term reduction"

(* Generators go into the signature, in order; macros ([let]) are only
   abbreviations and never reach the checker. *)
type env = { sgn : Signature.signature; macros : (string * value) list }

let empty = { sgn = []; macros = [] }

let bound env x = List.mem_assoc x env.macros || List.mem_assoc x env.sgn

(* Run a checker function, turning its errors into [Error]. *)
let checking f =
  try f () with Errors.CheckError e -> raise (Error (Errors.string_of_type_error e))

(* The context a type lives in, e.g. for [id(S)] or [gen t : S -> T]. *)
let context_of env (t : ty) : context =
  let sgn : Signature.checked_signature =
    { entries = env.sgn; connectivity = { pi_in_reduction_boundary = false; representative = [] } }
  in
  checking (fun () -> Check.check_ty sgn t)

let lookup env x : value =
  match List.assoc_opt x env.macros with
  | Some v -> v
  | None -> (
    match List.assoc_opt x env.sgn with
    | Some (Signature.Type _) -> VTy (BaseTy x)
    | Some (Signature.Substitution _) -> VSub (Var x)
    | Some (Signature.SubstitutionReduction _) -> VSubRed (Var x)
    | Some (Signature.Term _) -> VTm (Var x)
    | Some (Signature.TermReduction _) -> VTmRed (Var x)
    | None -> error "unbound name %s" x)

let is_reduction = function VSubRed _ | VTmRed _ -> true | _ -> false
let is_cell = function VSub _ | VTm _ -> true | _ -> false

let rec elab env (e : Surface.expr) : value =
  let cannot ?(hint = "") op a b =
    error "cannot %s a %s and a %s%s" op (sort a) (sort b) (if hint = "" then "" else "\nhint: " ^ hint)
  in
  match e with
  | Name x -> lookup env x
  | Seq (a, b) -> (
    match elab env a, elab env b with
    | VSub a, VSub b -> VSub (Compose (a, b))
    | VTm a, VTm b -> VTm (Compose (a, b))
    | a, b when is_reduction a && is_reduction b -> cannot "compose (;)" a b ~hint:"compose reductions with •"
    | a, b -> cannot "compose (;)" a b)
  | VComp (a, b) -> (
    match elab env a, elab env b with
    | VSubRed a, VSubRed b -> VSubRed (Compose (a, b))
    | VTmRed a, VTmRed b -> VTmRed (Compose (a, b))
    | a, b when is_cell a && is_cell b -> cannot "vertically compose (•)" a b ~hint:"compose 1-cells with ;"
    | a, b -> cannot "vertically compose (•)" a b)
  | LWhisker (a, b) -> (
    match elab env a, elab env b with
    | VSub s, VSubRed r -> VSubRed (LeftWhisker (s, r))
    | VTm t, VTmRed r -> VTmRed (LeftWhisker (t, r))
    | a, b -> cannot "left-whisker (◁)" a b)
  | RWhisker (a, b) -> (
    match elab env a, elab env b with
    | VSubRed r, VSub s -> VSubRed (RightWhisker (r, s))
    | VTmRed r, VTm t -> VTmRed (RightWhisker (r, t))
    | a, b -> cannot "right-whisker (▷)" a b)
  | Subst (a, s) -> (
    match elab env a, elab env s with
    | VTy t, VSub s -> VTy (SubTy (t, s))
    | VTm t, VSub s -> VTm (SubTm (t, s))
    | VTmRed r, VSub s -> VTmRed (SubRed (r, s))
    | a, s -> cannot "substitute ([ ])" a s)
  | Ctx es ->
    let add g e =
      match elab env e with
      | VTy t -> Extend (t, g)
      | v -> error "[ ] lists types, not a %s; extend a context with ." (sort v)
    in
    VCtx (List.fold_left add Nil es)
  | Extend (g, t) -> (
    match elab env g, elab env t with
    | VCtx g, VTy t -> VCtx (Extend (t, g))
    | g, t -> cannot "extend (.)" g t)
  | Id e -> (
    match elab env e with
    | VCtx g -> VSub (Id g)
    | VTy t -> VTm (Id (context_of env t, t))
    | VSub s -> VSubRed (Id s)
    | VTm t -> VTmRed (Id t)
    | v -> error "id of a %s" (sort v))
  | Pi e -> (
    match elab env e with
    | VTy t -> VSub (Weaken (context_of env t, t))
    | v -> error "π of a %s; expected a type" (sort v))
  | Map (t, r) -> (
    match elab env t, elab env r with
    | VTy t, VSubRed r -> VTm (Map (t, r))
    | t, r -> cannot "map" t r)
  | Ext e -> (
    match elab env e with
    | VTm t -> VSub (ExtendConTm t)
    | VTmRed r -> VSubRed (ExtendConRed r)
    | v -> error "ext of a %s; expected a term or term reduction" (sort v))

(* [gen x, y : decl]: one entry, checked with the signature so far. *)
let declare env (names : string list) (decl : Surface.decl) : env =
  let entry : Signature.entry =
    match decl with
    | Type None -> Type Nil
    | Type (Some c) -> (
      match elab env c with
      | VCtx g -> Type g
      | v -> error "a type is declared over a context, not a %s" (sort v))
    | Cell (a, b) -> (
      match elab env a, elab env b with
      | VCtx d, VCtx g -> Substitution (d, g)
      | VTy s, VTy t -> Term (context_of env s, s, t)
      | a, b -> error "a generator a -> b goes between two contexts or two types, not a %s and a %s" (sort a) (sort b))
    | Reduction (a, b) -> (
      match elab env a, elab env b with
      | VSub s, VSub s' -> SubstitutionReduction (s, s')
      | VTm t, VTm t' -> TermReduction (t, t')
      | a, b -> error "a reduction a => b goes between two substitutions or two terms, not a %s and a %s" (sort a) (sort b))
  in
  let add env x =
    if bound env x then error "%s is already defined" x;
    { env with sgn = env.sgn @ [ (x, entry) ] }
  in
  let env = List.fold_left add env names in
  ignore (checking (fun () -> Check.check_signature env.sgn));
  env

let define env x e =
  if bound env x then error "%s is already defined" x;
  { env with macros = (x, elab env e) :: env.macros }

(* The judgement [a] is well formed. *)
let formed env a : judgement =
  match a with
  | VCtx g -> Context g
  | VTy t -> Type (context_of env t, t)
  | VSub s -> Substitution s
  | VSubRed r -> SubstitutionReduction r
  | VTm t -> Term t
  | VTmRed r -> TermReduction r

(* The judgement [a] ≡ [b]. *)
let equal env a b : judgement =
  match a, b with
  | VCtx g, VCtx g' -> ContextEquality (g, g')
  | VTy t, VTy t' -> TypeEquality (context_of env t, t, t')
  | VSub s, VSub s' -> SubstitutionEquality (s, s')
  | VSubRed r, VSubRed r' -> SubstitutionReductionEquality (r, r')
  | VTm t, VTm t' -> TermEquality (t, t')
  | VTmRed r, VTmRed r' -> TermReductionEquality (r, r')
  | a, b -> error "cannot compare a %s with a %s" (sort a) (sort b)
