{
open Parser

exception Error of string
}

(* Identifiers may use letters from two-byte UTF-8 sequences (Greek,
   Turkish, …), so σ, ρ' and Γ are names. *)
let letter = ['a'-'z' 'A'-'Z' '_'] | ['\xc0'-'\xdf'] ['\x80'-'\xbf']
let ident = letter (letter | ['0'-'9' '\''])*

(* Every operator has an ASCII, a Unicode and a LaTeX spelling. *)
rule token = parse
  | [' ' '\t' '\r']+          { token lexbuf }
  | '\n'                      { Lexing.new_line lexbuf; token lexbuf }
  | "--" [^ '\n']*            { token lexbuf }
  | "gen"                     { GEN }
  | "let"                     { LET }
  | "type"                    { TYPE }
  | "#check"                  { CHECK }
  | "id"                      { ID }
  | "pi" | "π"                { PI }
  | "map"                     { MAP }
  | "ext"                     { EXT }
  | ident as x                { IDENT x }
  | ";"                       { SEMI }
  | "*" | "•" | "\\bullet"    { VCOMP }
  | "<|" | "◁" | "\\lw" | "\\triangleleft"  { LW }
  | "|>" | "▷" | "\\rw" | "\\triangleright" { RW }
  | "->" | "→" | "\\to"       { ARROW }
  | "=>" | "⇒" | "⇝" | "\\Rightarrow" | "\\rightsquigarrow" { SQUIG }
  | "=" | "≡" | "\\equiv"     { EQ }
  | "!=" | "≠" | "≢" | "\\neq" | "\\nequiv" { NEQ }
  | ","                       { COMMA }
  | "."                       { DOT }
  | ":"                       { COLON }
  | "("                       { LPAREN }
  | ")"                       { RPAREN }
  | "["                       { LBRACK }
  | "]"                       { RBRACK }
  | eof                       { EOF }
  | _ as c                    { raise (Error (Printf.sprintf "unexpected character %C" c)) }
