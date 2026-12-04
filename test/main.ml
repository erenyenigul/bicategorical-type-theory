(* Tests derived from the rules of strict, split BTT (thesis Figs 3.2–3.6).
   Each suite declares its generators in a signature; each positive test
   instantiates one rule with those generators and checks the conclusion
   with [Check.check]; negative tests check that ill-formed judgements and
   ill-formed signatures are rejected. *)

open Util

let suites =
  [
    Signatures.suite;
    Fig_3_2.suite;
    Fig_3_3.suite;
    Fig_3_4.suite;
    Fig_3_5.suite;
    Fig_3_6.suite;
  ]
  @ Wires.suites
  @ Stress.suites

let () =
  let total = ref 0 and failed = ref 0 in
  List.iter
    (fun { title; signature; tests } ->
      Printf.printf "\n%s\n%!" (bold (cyan title));
      List.iter
        (fun t ->
          incr total;
          match run_test signature t with
          | Pass -> ()
          | Fail -> incr failed)
        tests)
    suites;
  let failed = !failed in
  Printf.printf "\n%s %s, %s\n"
    (bold (Printf.sprintf "%d/%d" (!total - failed) !total))
    (green "passed")
    ((if failed > 0 then red else dim) (Printf.sprintf "%d failed" failed));
  if failed > 0 then exit 1
