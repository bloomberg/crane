(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Whether evaluating an expression may have an effect.  See
    [operation_effects.mli]. *)

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t

module Op = Base.Mapping_operation

let rec expr (e : expr) : bool =
  match e with
  | Entity (r, _, _) when Base.Table.is_mapped_operation r -> (Op.find r).purity <> Pure
  | Lambda _ -> false
  | Call (_, Lambda l, args) -> stmts l.body || List.exists expr args
  | e ->
    let found = ref false in
    Cpp_ir.Subterms.expr
      ~expr:(fun e -> if not !found then found := expr e)
      ~stmts:(fun ss -> if not !found then found := stmts ss)
      e;
    !found

and stmts (ss : stmt list) : bool = List.exists stmt ss

and stmt (s : stmt) : bool =
  let found = ref false in
  Cpp_ir.Subterms.stmt
    ~expr:(fun e -> if not !found then found := expr e)
    ~stmts:(fun ss -> if not !found then found := stmts ss)
    s;
  !found

let may_have_effect = expr
