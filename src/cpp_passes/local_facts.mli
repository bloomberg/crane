(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What the passes that drop, propagate and inline locals ({!Dead_stores},
    {!Copies}, {!Single_uses}, {!Temporaries}) share: what a statement binds
    and assigns, and the one rewrite putting a value back where a variable
    holding it is read.  Whether an expression may have an effect is
    {!Effects}'s. *)

open Names

(** What [s] itself binds other than by a declaration -- by reference, or
    at a type not said there: a structured binding's names, a range loop's
    variable, a match's bindings. *)
val bound_otherwise : Cpp_ir.Lowered.Stmt.t -> Id.t list

(** The view a pure operation mapping reads through, where the expression
    is that read written as the operation's structured body: [*v], what a
    pointer-like view points to ([read_ref]), or [v[i]], an element of it
    ([read_array]).  {!Erasure.drop_local_derefs} writes a read whose text
    dereferences a view so. *)
val view_read : Cpp_ir.Lowered.Expr.t -> Cpp_ir.Lowered.Expr.t option

(** The variable a statement assigns, and the value: [x = e;] in any of its
    forms, or a mapping's store [%a0 = %a1] on a local that scalar
    replacement left ({!Erasure.drop_local_derefs}). *)
val store : Cpp_ir.Lowered.Stmt.t -> (Id.t * Cpp_ir.Lowered.Expr.t) option

(** The variables a statement list assigns, at any depth:
    {!Cpp_ir.Variables.assigned}, and the mapping stores {!store} reads. *)
val assigned_in : Cpp_ir.Lowered.Stmt.t list -> Id.Set.t

(** [rewrite_read ~beside ~at x e] is [e] with its one read of [x]
    rewritten by [at], where that read is evaluated whenever [e] is -- not
    inside a lambda, a conditional, [&&] or [||] -- and every operand
    evaluated beside an operand on the way to it satisfies [beside].  [at]
    is asked of each subexpression on the way, first [e] itself, and answers
    what replaces the read it is ([Local x], or a move of it), or [None].
    [None] where [e] reads [x] other than once so, or [at] replaces no
    read. *)
val rewrite_read :
  beside:(Cpp_ir.Lowered.Expr.t -> bool) ->
  at:(Cpp_ir.Lowered.Expr.t -> Cpp_ir.Lowered.Expr.t option) ->
  Id.t ->
  Cpp_ir.Lowered.Expr.t ->
  Cpp_ir.Lowered.Expr.t option

(** [declared_types signature body]: the type of each variable of [body], a
    body of [signature], declared once only -- a parameter included -- at a
    type said where it is declared. *)
val declared_types :
  Cpp_ir.Lowered.phase Cpp_ir.Decl.signature -> Cpp_ir.Lowered.Stmt.t list -> Cpp_ir.Lowered.Type.t Id.Map.t
