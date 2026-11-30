(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** C++ declarations ({!Grammar.Decl}), with the families only a declaration
    names. *)

include Grammar.Decl
module Namespace = Grammar.Namespace
module Variable = Grammar.Variable
module Enum = Grammar.Enum
module Constexpr = Grammar.Constexpr

(** What a body is the body of: its parameters, how each is passed, and
    what it returns. *)
type 'p signature = {
  params : (Names.Id.t * 'p Grammar.Type.t) list;
  modes : (Names.Id.t * Grammar.Param_mode.t) list;
  return_type : 'p Grammar.Type.t;
}

(** [map_bodies f d] is [d] with [f s body] for the body of every function
    and method [d] defines, [s] what it is the body of: a member function in
    its struct, nested or merged, and one defined out of line, both where
    its struct declares it and where it is defined. *)
let map_bodies (f : 'p signature -> 'p Grammar.Stmt.t list -> 'p Grammar.Stmt.t list) (d : 'p t) : 'p t =
  let method_ (m : 'p Grammar.Method.t) : 'p Grammar.Method.t =
    {m with body = f {params = m.params; modes = m.modes; return_type = m.return_type} m.body}
  in
  let rec member ((m, a, b) : 'p Grammar.Field.member) : 'p Grammar.Field.member =
    match m with
    | Method mt -> (Method (method_ mt), a, b)
    | Nested_struct (ctor, x, ms) -> (Nested_struct (ctor, x, List.map member ms), a, b)
    | Out_of_line_declaration (Method mt) -> (Out_of_line_declaration (Method (method_ mt)), a, b)
    | _ -> (m, a, b)
  in
  let rec decl (d : 'p t) : 'p t =
    match d with
    | Function ({shape = Definition (params, body); _} as fn) ->
      Function
        {fn with shape = Definition (params, f {params; modes = fn.modes; return_type = fn.return_type} body)}
    | Template (ps, c, d) -> Template (ps, c, decl d)
    | Namespace (x, ds) -> Namespace (x, List.map decl ds)
    | Struct s -> Struct {s with fields = List.map member s.fields}
    | Merged_struct_members s -> Merged_struct_members {s with fields = List.map member s.fields}
    | Member_definition ({member = Method mt; _} as md) -> Member_definition {md with member = Method (method_ mt)}
    | _ -> d
  in
  decl d
