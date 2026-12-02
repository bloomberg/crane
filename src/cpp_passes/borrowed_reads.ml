(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Reads through a view bound by [const] reference.  See
    [borrowed_reads.mli]. *)

open Names

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type decl = Cpp_ir.Lowered.Decl.t
type phase = Cpp_ir.Lowered.phase

module V = Cpp_ir.Variables
module Op = Base.Mapping_operation

(* The variable whose storage the read [e] denotes, where [e] is a pure
   operation's dereference of an argument it is given as a view and reads a
   component of, and that argument a path from the variable, the view's
   conversion included. *)
let read_root (e : expr) : Id.t option =
  match e with
  | Foreign (_, {custom; pieces = [Text star; Value i]; values; _})
    when String.equal (String.trim star) "*" && Op.is_operation_head custom -> (
    let op = Op.find custom in
    let reads (a : Op.argument) =
      List.exists
        (function Base.Mapping_descriptor.Reads_component p -> String.equal p.path_argument a.name | _ -> false)
        op.facts
    in
    match (op.purity, op.result, List.find_opt (fun (a : Op.argument) -> a.position = i) op.arguments) with
    | Pure, Return_value, Some ({view = Some _; _} as a) when reads a -> (
      let converted (v : expr) =
        match v with
        | Foreign (_, {custom = c; pieces = Value 0 :: after; values = [v]; _})
          when GlobRef.CanOrd.equal c custom && List.for_all (function Cpp_ir.Foreign.Text _ -> true | _ -> false) after ->
          v
        | v -> v
      in
      match List.nth_opt values i with Some v -> Simplify.path_root (converted v) | None -> None )
    | _ -> None )
  | _ -> None

(* Whether some expression of [stmts] may have an effect. *)
let any_effect fx (stmts : stmt list) =
  let exception Found in
  let rec v : phase Cpp_ir.Children.visitor =
    {expr = (fun e -> if Effects.may_have_effect fx e then raise_notrace Found); stmt = (fun s -> Cpp_ir.Children.stmt v s); type_ = ignore}
  in
  match List.iter (Cpp_ir.Children.stmt v) stmts with () -> false | exception Found -> true

(* [stmts] up to the last that mentions [x]. *)
let live x (stmts : stmt list) =
  let rec go acc pending = function
    | [] -> List.rev acc
    | s :: rest ->
      let pending = s :: pending in
      if V.mem x (V.free_in_stmt s) then go (pending @ acc) [] rest else go acc pending rest
  in
  go [] [] stmts

let transform_decl (d : decl) : decl =
  let fx = Effects.of_decl d in
  let rec stmts (ss : stmt list) : stmt list =
    match ss with
    | [] -> []
    | (Bind_variable (x, Declare (ty, binder), rhs) as s) :: rest -> (
      let s = Cpp_ir.Map.stmt (rw ()) s in
      match (ty, read_root rhs) with
      | (Reference _ | Const (Reference _)), _ | _, None -> s :: stmts rest
      | _, Some v ->
        let upto = live x rest in
        let assigned = Local_facts.assigned_in rest in
        if (ty = Auto || Simplify.worth_moving ty)
           && (not (any_effect fx upto))
           && (not (V.read_in_lambda x rest))
           && not (Id.Set.mem x assigned || Id.Set.mem v assigned || Simplify.takes_from v rest || Simplify.takes_from x rest)
        then
          let ty : Cpp_ir.Lowered.Type.t = match ty with Const _ -> ty | _ -> Const ty in
          Bind_variable (x, Declare (Reference (Lvalue, ty), binder), rhs) :: stmts rest
        else s :: stmts rest )
    | s :: rest -> Cpp_ir.Map.stmt (rw ()) s :: stmts rest
  and rw () = Cpp_ir.Map.make ~stmts ~expr:(fun e -> Cpp_ir.Map.expr (rw ()) e) ~stmt:(fun s -> Cpp_ir.Map.stmt (rw ()) s) ~type_:Fun.id () in
  Cpp_ir.Map.decl (rw ()) d
