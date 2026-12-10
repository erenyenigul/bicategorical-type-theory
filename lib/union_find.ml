(* Union-find over any values, compared structurally. [union] makes the
   smaller root the parent, so every root is the least element of its class,
   whatever the order of the unions. A value never added is its own class. *)

type 'a t = ('a, 'a) Hashtbl.t

let create () : 'a t = Hashtbl.create 16

let rec find (uf : 'a t) (x : 'a) : 'a =
  match Hashtbl.find_opt uf x with
  | None -> x
  | Some p ->
    let root = find uf p in
    Hashtbl.replace uf x root;   (* path compression *)
    root

let union (uf : 'a t) (a : 'a) (b : 'a) : unit =
  let ra = find uf a and rb = find uf b in
  if ra < rb then Hashtbl.replace uf rb ra
  else if rb < ra then Hashtbl.replace uf ra rb