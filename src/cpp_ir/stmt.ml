(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** C++ statements ({!Grammar.Stmt}), with the families only a statement
    names. *)

include Grammar.Stmt
module Binding = struct
  include Grammar.Binding

  (** The type a declaring, non-static, binding writes and the Core binder
      it stands for: [auto] for a deduced one. *)
  let written : type p. p t -> (p Grammar.Type.t * Core.Binder.t option) option = function
    | Declare (t, b) -> Some (t, b)
    | Declare_deduced (_, b) -> Some (Auto, b)
    | Existing | Declare_static _ -> None
end
module Match = struct
  include Grammar.Match

  let is_v v = Names.Id.to_string v = "v"

  (** [scrut] read through the pointer a dereferenced local is, [( *p).v()]
      as [p->v()], which needs no local of its own. *)
  let through_pointer (scrut : 'p scrutinee) : 'p scrutinee =
    match scrut.expr with
    | Call (_, Access (Dot, Dereference (Local p), v), []) when is_v v ->
      {scrut with expr = Access_call (Arrow, Local p, v, []); access = Arrow}
    | _ -> scrut

  (** The variant [scrut] reads, through a local or the receiver, as an
      lvalue: [p->v()], or [p->v_mut()] where it owns it. *)
  let variant (scrut : 'p scrutinee) : 'p Grammar.Expr.t option =
    let v = Names.Id.of_string (if scrut.owned then "v_mut" else "v") in
    let named : 'p Grammar.Expr.t -> bool = function Local _ | This | Dereference This -> true | _ -> false in
    match (through_pointer scrut).expr with
    | Access_call (Arrow, obj, v', []) when is_v v' && named obj -> Some (Access_call (Arrow, obj, v, []))
    | Call (sg, Access (Dot, obj, v'), []) when is_v v' && named obj -> Some (Call (sg, Access (Dot, obj, v), []))
    | _ -> None
end
module Custom_match = Grammar.Custom_match
module Foreign_block = Grammar.Foreign_block
module Precondition = Grammar.Precondition
