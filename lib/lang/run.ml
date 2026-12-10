(* Running a .btt file: declarations in order, each #check against the
   generators declared before it. A bad declaration stops the run; a failed
   #check is reported and the run goes on. *)

open Surface

(* The command as written, on one line. *)
let source_text src { span = start, stop; _ } =
  String.sub src start (stop - start)
  |> String.split_on_char '\n' |> List.map String.trim |> String.concat " "

let check_judgement env j =
  match Check.check env.Elab.sgn j with
  | Success -> Ok ()
  | Failure err -> Error (Errors.string_of_type_error err)

(* The boundary of a well-formed [v], in normal form: its type line, then
   the context it lives in, if it has one. Each part is normalized and read
   back, so equal boundaries print the same. *)
let boundary env (v : Elab.value) : string list =
  let sgn = Check.check_signature env.Elab.sgn in
  let ctx g = Print.context (Readback.context (Normalize.context sgn g)) in
  let ty t = Print.ty (Readback.ty (Normalize.ty sgn t)) in
  let sub s = Print.substitution (Readback.substitution (Normalize.substitution sgn s)) in
  let tm t = Print.term (Readback.term (Normalize.term sgn t)) in
  let in_ g = "in " ^ ctx g in
  match v with
  | VCtx _ -> [ "a context" ]
  | VTy t -> [ "a type"; in_ (Check.check_ty sgn t) ]
  | VSub s ->
    let (b : Check.substitution_boundary) = Check.check_substitution sgn s in
    [ Printf.sprintf ": %s → %s" (ctx b.domain) (ctx b.codomain) ]
  | VSubRed r ->
    let (b : Check.substitution_reduction_boundary) = Check.check_substitution_reduction sgn r in
    [ Printf.sprintf ": %s ⇒ %s : %s → %s" (sub b.domain) (sub b.codomain) (ctx b.parallel.domain) (ctx b.parallel.codomain) ]
  | VTm t ->
    let (b : Check.term_boundary) = Check.check_term sgn t in
    [ Printf.sprintf ": %s → %s" (ty b.domain) (ty b.codomain); in_ b.context ]
  | VTmRed r ->
    let (b : Check.term_reduction_boundary) = Check.check_term_reduction sgn r in
    [ Printf.sprintf ": %s ⇒ %s : %s → %s" (tm b.domain) (tm b.codomain) (ty b.parallel.domain) (ty b.parallel.codomain);
      in_ b.context ]

(* ------------------------------------------------------------------ *)
(* Output: one block per result, the location last so that file:line
   stays clickable in a terminal. Colours unless NO_COLOR is set. *)

let use_color = Sys.getenv_opt "NO_COLOR" = None
let style code s = if use_color then "\027[" ^ code ^ "m" ^ s ^ "\027[0m" else s
let pass = style "32" "✓"
let fail = style "31" "✗"
let dim = style "2"

(* [mark subject], then [details] (each may span lines), then [loc]. *)
let report mark subject details loc =
  Printf.printf "%s %s\n" mark subject;
  details
  |> List.concat_map (String.split_on_char '\n')
  |> List.filter (fun l -> String.trim l <> "")
  |> List.iter (Printf.printf "    %s\n");
  Printf.printf "    %s\n\n" (dim loc)

(* [Ok v] when the check holds ([v]: the value whose boundary to show, if
   any), [Error why] when it does not. *)
let run_check env (c : check) : (Elab.value option, string) result =
  match c with
  | Formed a ->
    let a = Elab.elab env a in
    Result.map (fun () -> Some a) (check_judgement env (Elab.formed env a))
  | Equal (a, b) ->
    let a = Elab.elab env a in
    Result.map (fun () -> Some a) (check_judgement env (Elab.equal env a (Elab.elab env b)))
  | Distinct (a, b) -> (
    let a = Elab.elab env a and b = Elab.elab env b in
    (* both sides must be well formed; only then is "not equal" meaningful *)
    match check_judgement env (Elab.formed env a), check_judgement env (Elab.formed env b) with
    | Error why, _ | _, Error why -> Error why
    | Ok (), Ok () -> (
      match check_judgement env (Elab.equal env a b) with
      | Ok () -> Error "the two sides are equal"
      | Error _ -> Ok None))

(* Runs [src]; returns the number of failures (a stopped run counts one).
   Prints the last #check, and earlier ones only when they fail, then a
   count; with [all], every #check. *)
let run_string ?(all = false) ?(file = "<input>") (src : string) : int =
  let lexbuf = Lexing.from_string src in
  Lexing.set_filename lexbuf file;
  let where line = Printf.sprintf "%s:%d" file line in
  match Parser.file Lexer.token lexbuf with
  | exception (Lexer.Error _ | Parser.Error as e) ->
    let pos = lexbuf.lex_start_p in
    let msg = match e with Lexer.Error m -> m | _ -> "syntax error" in
    report fail msg [] (where pos.pos_lnum);
    1
  | commands ->
    let last_check =
      List.fold_left (fun last c -> match c.desc with Check _ -> Some c.line | _ -> last) None commands
    in
    let checks = ref 0 in
    let rec go env failures = function
      | [] ->
        Printf.printf "%d checks, %s\n" !checks
          (if failures = 0 then style "32" "all passed" else style "31" (Printf.sprintf "%d failed" failures));
        failures
      | c :: rest -> (
        match c.desc with
        | Gen (xs, d) -> (
          match Elab.declare env xs d with
          | env -> go env failures rest
          | exception Elab.Error msg ->
            report fail (source_text src c) [ msg; dim "stopped here: nothing below this line was run" ] (where c.line);
            failures + 1)
        | Let (x, e) -> (
          match Elab.define env x e with
          | env -> go env failures rest
          | exception Elab.Error msg ->
            report fail (source_text src c) [ msg; dim "stopped here: nothing below this line was run" ] (where c.line);
            failures + 1)
        | Check k ->
          let result = try run_check env k with Elab.Error msg -> Error msg in
          incr checks;
          let shown = all || Some c.line = last_check || Result.is_error result in
          (match result with
           | _ when not shown -> ()
           | Ok v -> report pass (source_text src c) (Option.fold ~none:[] ~some:(boundary env) v) (where c.line)
           | Error why -> report fail (source_text src c) [ why ] (where c.line));
          go env (if Result.is_ok result then failures else failures + 1) rest)
    in
    go Elab.empty 0 commands

let run_file ?all (path : string) : int =
  let src = In_channel.with_open_bin path In_channel.input_all in
  run_string ?all ~file:path src
