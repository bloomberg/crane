(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What the passes that drop, propagate and inline locals ({!Dead_stores},
    {!Copies}, {!Single_uses}, {!Temporaries}) share: what a statement binds
    and assigns, whether an expression may have an effect, and the one
    rewrite putting a value back where a variable holding it is read. *)

open Names

(** What [s] itself binds other than by a declaration -- by reference, or
    at a type not said there: a structured binding's names, a range loop's
    variable, a match's bindings. *)
val bound_otherwise : Cpp_ir.Lowered.Stmt.t -> Id.t list

(** The variable a statement assigns, and the value: [x = e;] in any of its
    forms, or a mapping's store [%a0 = %a1] on a local that scalar
    replacement left ({!Erasure.drop_local_derefs}). *)
val store : Cpp_ir.Lowered.Stmt.t -> (Id.t * Cpp_ir.Lowered.Expr.t) option

(** The variables a statement list assigns, at any depth:
    {!Cpp_ir.Variables.assigned}, and the mapping stores {!store} reads. *)
val assigned_in : Cpp_ir.Lowered.Stmt.t list -> Id.Set.t

(** Whether evaluating [e] has no effect: it calls no function but a
    constructor (or its factory), a pure mapped operation or a mapping's
    text whose type is no monadic action, and runs no lambda. *)
val effect_free : Cpp_ir.Lowered.Expr.t -> bool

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
