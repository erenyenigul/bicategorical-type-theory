(* bicategorical-tt [--all] FILE.btt: runs the declarations and #checks in
   FILE. Prints the last #check and any that fail; --all prints every one. *)

open Bicategorical_tt

let () =
  match Array.to_list Sys.argv with
  | [ _; path ] -> exit (if Lang.Run.run_file path = 0 then 0 else 1)
  | [ _; "--all"; path ] | [ _; path; "--all" ] -> exit (if Lang.Run.run_file ~all:true path = 0 then 0 else 1)
  | _ ->
    prerr_endline "usage: bicategorical-tt [--all] FILE.btt";
    exit 2
