(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names

(* Whether [s] is spelled as a positional template parameter: a capital and
   digits ([T1], [F0]). *)
let positional s =
  String.length s >= 2
  && s.[0] >= 'A'
  && s.[0] <= 'Z'
  && String.for_all (fun c -> c >= '0' && c <= '9') (String.sub s 1 (String.length s - 1))

(* The name the abstraction binding [binder] takes under [outer], the names
   of the abstractions around it. *)
let name outer binder =
  let base =
    match binder with
    | Core.Binder_name.Source id | Core.Binder_name.Generated id ->
      let s = Base.Common.modular_rename id in
      if s = "" || s.[0] = '_' || positional s then "T" else s
    | Core.Binder_name.Anonymous -> "T"
  in
  let rec fresh k =
    let x = Id.of_string (if k = 0 then base else base ^ "_" ^ string_of_int k) in
    if List.exists (Id.equal x) outer then fresh (k + 1) else x
  in
  fresh 0

(* [t], an annotation under the abstractions named [names] (innermost
   first), with every read of their variables named; [under] more
   quantifiers of [t]'s own, whose variables it keeps reading as bound. *)
let type_ ?(under = 0) names t =
  if names = [] then t
  else
    Base.Type_util.map_bound
      (fun k i ->
        match if i > k + under then List.nth_opt names (i - k - under - 1) else None with
        | Some x -> Core.Type.Skolem x
        | None -> Core.Type.Bound i )
      t

let rec expr names (e : Core.Expr.t) : Core.Expr.t =
  match e with
  | Core.Expr.Type_lambda {binder; body; body_type; instantiation} ->
    let x = name names binder in
    let names' = x :: names in
    (* The body type is the quantifier's body: its own variable stays
       [Bound 1]. *)
    Core.Expr.Type_lambda
      { binder = Core.Binder_name.Generated x;
        body = expr names' body;
        body_type = type_ ~under:1 names body_type;
        instantiation }
  | e -> Base.Core_util.ast_map (expr names) (if names = [] then e else annotate names e)

(* [e]'s own annotations named, its subterms left as they are. *)
and annotate names (e : Core.Expr.t) : Core.Expr.t =
  let f = type_ names in
  match e with
  | Core.Expr.Lambda l -> Core.Expr.Lambda {l with parameter_type = f l.parameter_type}
  | Core.Expr.Let l -> Core.Expr.Let {l with binder_type = f l.binder_type}
  | Core.Expr.Global u -> Core.Expr.Global (Core.Global_use.map_types f u)
  | Core.Expr.Construct c -> Core.Expr.Construct {c with result_type = f c.result_type}
  | Core.Expr.Match m ->
    Core.Expr.Match
      { m with
        scrutinee_type = f m.scrutinee_type;
        branches =
          Array.map
            (fun (b : _ Core.Match.Branch.at) ->
              {b with binders = List.map (fun (x, t) -> (x, f t)) b.binders; result_type = f b.result_type} )
            m.branches }
  | Core.Expr.Fixpoint g -> Core.Expr.Fixpoint (Core.Recursion.Group.map f Fun.id g)
  | Core.Expr.Cofixpoint g -> Core.Expr.Cofixpoint (Core.Recursion.Group.map f Fun.id g)
  | Core.Expr.Coerce c -> Core.Expr.Coerce {c with source_type = f c.source_type; target_type = f c.target_type}
  | Core.Expr.Instantiate i -> Core.Expr.Instantiate {i with type_argument = f i.type_argument}
  | e -> e

let structure =
  Modutil.map_struct_decls (function
    | Core.Decl.Value v -> Core.Decl.Value {v with body = expr [] v.body}
    | Core.Decl.Recursive_group fds ->
      Core.Decl.Recursive_group
        (Core.Nonempty.map (fun (fd : Core.Recursion.Definition.t) -> {fd with body = expr [] fd.body}) fds)
    | d -> d )
