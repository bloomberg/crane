(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A statement stepping a local by one is the step.  See
    [increments.mli]. *)

open Names

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t

(* Whether [e] is the integer literal one. *)
let one (e : expr) =
  match e with
  | Literal (Int 1) -> true
  | Literal (Integer (_, v)) -> Z.equal v Z.one
  | Numeral (_, n) -> Z.equal n.value Z.one
  | _ -> false

(* The step [x = e] is, where [e] is [x + 1], [1 + x] or [x - 1]. *)
let step x (e : expr) : Cpp_ir.Unary_operator.t option =
  let is_x (e : expr) = match e with Local y -> Id.equal x y | _ -> false in
  match e with
  | Binary (Add, a, b) | Mapped_operation (_, Binary (Add, a, b)) when (is_x a && one b) || (one a && is_x b) ->
    Some Increment
  | Binary (Subtract, a, b) | Mapped_operation (_, Binary (Subtract, a, b)) when is_x a && one b -> Some Decrement
  | _ -> None

let rec stmt (s : stmt) : stmt =
  match s with
  | Bind_variable (x, Existing, e)
  | Assign (Local x, e)
  | Expression (Binary (Assign, Local x, e) | Mapped_operation (_, Binary (Assign, Local x, e))) -> (
    match step x e with Some o -> Expression (Unary (o, Local x)) | None -> s )
  | _ -> Cpp_ir.Map.stmt (children ()) s

and expr e = Cpp_ir.Map.expr (children ()) e
and children () = Cpp_ir.Map.make ~expr ~stmt ~type_:Fun.id ()

let transform_decl d = Cpp_ir.Map.decl (children ()) d
