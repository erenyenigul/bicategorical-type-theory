(* Shared test harness and fixtures.

   Constructor names (Id, Var, Compose, ...) are shared between the
   syntactic categories; OCaml picks the right one from the expected type. *)

open Bicategorical_tt
open Syntax

(* ------------------------------------------------------------------ *)
(* Test harness *)

type expectation = Accept | Reject

(* [extra] extends the suite's signature for this test only. *)
type test = {
  name : string;
  extra : Signature.signature;
  judgement : judgement;
  expect : expectation;
}

let accept ?(extra = []) name judgement = { name; extra; judgement; expect = Accept }
let reject ?(extra = []) name judgement = { name; extra; judgement; expect = Reject }

(* The empty context is always well formed, so only the entry is tested. *)
let reject_entry name n entry = reject ~extra:[ (n, entry) ] name (Context Nil)

(* A figure's tests, checked under its signature. *)
type suite = { title : string; signature : Signature.signature; tests : test list }

type result = Pass | Fail

(* ANSI colours; disabled when NO_COLOR is set (https://no-color.org). *)
let use_color = Sys.getenv_opt "NO_COLOR" = None

let style code s = if use_color then "\027[" ^ code ^ "m" ^ s ^ "\027[0m" else s
let bold = style "1"
let dim = style "2"
let red = style "31"
let green = style "32"
let cyan = style "36"

let tag_pass = green "[PASS]"
let tag_fail = bold (red "[FAIL]")

(* A labelled detail line printed under a test, e.g. "expected: accept". *)
let detail label value = Printf.sprintf "%s %s" (dim (Printf.sprintf "%-9s" (label ^ ":"))) value

let print_details lines = List.iter (fun l -> Printf.printf "         %s\n" l) lines

let run_test (sgn : Signature.signature) (t : test) : result =
  let outcome =
    match Check.check (sgn @ t.extra) t.judgement with
    | Success -> Ok ()
    | Failure err -> Error (Errors.string_of_type_error err)
    | exception e -> Error ("exception " ^ Printexc.to_string e)
  in
  let fail details =
    Printf.printf "  %s %s\n" tag_fail (bold t.name);
    print_details details;
    Printf.printf "%!";
    Fail
  in
  match t.expect, outcome with
  | Accept, Ok () | Reject, Error _ ->
      Printf.printf "  %s %s\n%!" tag_pass t.name;
      Pass
  | Accept, Error msg ->
      fail [ detail "expected" (green "accept"); detail "got" (red "reject") ^ dim " — " ^ msg ]
  | Reject, Ok () -> fail [ detail "expected" (green "reject"); detail "got" (red "accept") ]
