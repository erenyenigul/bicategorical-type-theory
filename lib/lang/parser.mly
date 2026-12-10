%{
open Surface

let command (startpos, endpos) desc =
  { line = startpos.Lexing.pos_lnum;
    span = (startpos.Lexing.pos_cnum, endpos.Lexing.pos_cnum);
    desc }
%}

%token <string> IDENT
%token GEN LET TYPE CHECK ID PI MAP EXT
%token SEMI VCOMP LW RW ARROW SQUIG EQ NEQ
%token COMMA DOT COLON LPAREN RPAREN LBRACK RBRACK EOF

(* Loosest first. So  α ▷ s • σ  is  (α ▷ s) • σ,  r ▷ s ; t  is  r ▷ (s ; t),
   and  s ◁ r ▷ t  is  s ◁ (r ▷ t). Tighter than all of them: Γ.S, and
   tighter still a[s], so  Γ.T[s]  is  Γ.(T[s]). *)
%left VCOMP
%right LW
%left RW
%left SEMI

%start <Surface.command list> file

%%

file:
  | cs = command* EOF { cs }

command:
  | GEN xs = separated_nonempty_list(COMMA, IDENT) COLON d = decl
      { command $loc (Gen (xs, d)) }
  | LET x = IDENT EQ e = expr          { command $loc (Let (x, e)) }
  | CHECK e = expr                     { command $loc (Check (Formed e)) }
  | CHECK a = expr EQ b = expr         { command $loc (Check (Equal (a, b))) }
  | CHECK a = expr NEQ b = expr        { command $loc (Check (Distinct (a, b))) }

decl:
  | TYPE                               { Type None }
  | TYPE c = expr                      { Type (Some c) }
  | a = expr ARROW b = expr            { Cell (a, b) }
  | a = expr SQUIG b = expr            { Reduction (a, b) }

expr:
  | a = expr VCOMP b = expr            { VComp (a, b) }
  | a = expr LW b = expr               { LWhisker (a, b) }
  | a = expr RW b = expr               { RWhisker (a, b) }
  | a = expr SEMI b = expr             { Seq (a, b) }
  | a = dotted                         { a }

dotted:
  | a = postfix                        { a }
  | g = dotted DOT t = postfix         { Extend (g, t) }

postfix:
  | a = atom                           { a }
  | a = postfix LBRACK s = expr RBRACK { Subst (a, s) }

atom:
  | x = IDENT                          { Name x }
  | LBRACK es = separated_list(COMMA, expr) RBRACK          { Ctx es }
  | LPAREN e = expr RPAREN             { e }
  | ID LPAREN e = expr RPAREN          { Id e }
  | ID LBRACK es = separated_list(COMMA, expr) RBRACK       { Id (Ctx es) }
  | PI LPAREN e = expr RPAREN          { Pi e }
  | MAP LPAREN t = expr COMMA r = expr RPAREN               { Map (t, r) }
  | EXT LPAREN e = expr RPAREN         { Ext e }
