(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A move of a local whose value is copied as its bits is the local.  See
    [plain_moves.mli]. *)

open Names

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type ty = Cpp_ir.Lowered.Type.t

(** Whether a value of type [t] is copied as its bits: a builtin scalar, a
    pointer, an enumeration, a typed mapping's [BitCopy] type, a type a
    legacy mapping spells as a scalar ([nat] as [uint64_t]), a custom
    type spelled as such a type argument (an erased [itree E nat]), or one
    of these [const] or behind a [const] reference.  A type variable, a
    deduced type and anything else may hold a value worth moving. *)
let rec bit_copied (t : ty) =
  match t with
  | Const t | In_namespace (_, t) | Reference (Lvalue, Const t) -> bit_copied t
  | Pointer _ -> true
  | Named (x, []) -> Base.Table.is_trivially_copyable_cpp_name (Id.to_string x)
  | External (s, []) -> Base.Table.is_trivially_copyable_cpp_name s
  | Entity_application (r, xs, _) -> global_bit_copied r xs
  | Foreign {custom = r; types = xs; _} -> global_bit_copied r xs
  | _ -> false

(* Whether the global type [r] at [xs] is copied as its bits, a mapping's
   instantiated text included. *)
and global_bit_copied r (xs : ty list) =
  match Base.Type_util.spelled_as_argument r with
  | Some k -> ( match List.nth_opt xs k with Some t -> bit_copied t | None -> false )
  | None ->
    if Base.Mapping_plan.is_type_head r then (Base.Mapping_plan.find r).copy = Base.Mapping_descriptor.Bit_copy
    else xs = [] && (Base.Table.is_enum_inductive r || Base.Table.is_custom_scalar_ref r)

(* [env], the locals in scope copied as their bits ({!bit_copied}), after
   [x] is declared at [t]. *)
let declare (env : Id.Set.t) x (t : ty option) =
  match t with Some t when bit_copied t -> Id.Set.add x env | _ -> Id.Set.remove x env

(* [env] after the statement [s], which may declare a local. *)
let after env (s : stmt) =
  match s with
  | Declare (x, t, _) | Declare_value_initialized (x, t) | Bind_variable (x, Declare (t, _), _) ->
    declare env x (Some t)
  | Bind_variable (x, Declare_deduced (Typed t, _), _) -> declare env x (Some t)
  | Structured_binding (Owned ts, xs, _) -> List.fold_left2 (fun env x t -> declare env x (Some t)) env xs ts
  | _ -> List.fold_left (fun env x -> Id.Set.remove x env) env (Cpp_ir.Variables.declared [s])

(* [env] without what [ss] declares anywhere: the statements of a nested
   list declare theirs again in order, with their types, and what binds a
   name otherwise -- a match's bindings -- is not known to be bit-copied. *)
let without_declared env (ss : stmt list) =
  List.fold_left (fun env x -> Id.Set.remove x env) env (Cpp_ir.Variables.declared ss)

let rec block env (ss : stmt list) : stmt list =
  match ss with
  | [] -> []
  | s :: rest ->
    let s' = stmt env s in
    s' :: block (after env s) rest

and stmt env (s : stmt) : stmt = Cpp_ir.Map.stmt (rw (without_declared env [s])) s

and expr env (e : expr) : expr =
  match e with
  | Move (Local x) when Id.Set.mem x env -> Local x
  | Lambda l -> Cpp_ir.Map.expr (rw (with_params (without_declared env l.body) l.params)) e
  | _ -> Cpp_ir.Map.expr (rw env) e

and with_params env params =
  List.fold_left (fun env (t, x) -> match x with Some x -> declare env x (Some t) | None -> env) env params

and rw env = Cpp_ir.Map.make ~stmts:(block env) ~expr:(expr env) ~stmt:(stmt env) ~type_:Fun.id ()

let transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t =
  let params ps = List.fold_left (fun env (x, t) -> declare env x (Some t)) Id.Set.empty ps in
  Cpp_ir.Decl.map_bodies (fun s body -> block (params s.params) body)

(* A move of an argument a call passes to a [const] reference parameter of
   its callee, as the callee's plan in [u] says, moves nothing. *)
let drop_lent u : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t =
  let modes r = Option.bind (Core_plan.Callable_abi.lookup u.Unit_plan.Context.callables r) Core_plan.Callable_abi.modes in
  let rec expr (e : expr) : expr =
    match e with
    | Call (sg, (Entity (r, _, _) as f), args) when not (Base.Table.is_custom r) -> (
      let args = List.map expr args in
      match modes r with
      | Some modes when List.length modes = List.length args ->
        let arg (m : Cpp_ir.Param_mode.t) (a : expr) : expr =
          match (m.form, a) with By_const_reference, Move a -> a | _ -> a
        in
        Call (sg, f, List.map2 arg modes args)
      | _ -> Call (sg, f, args) )
    | _ -> Cpp_ir.Map.expr (children ()) e
  and stmt s = Cpp_ir.Map.stmt (children ()) s
  and children () = Cpp_ir.Map.make ~expr ~stmt ~type_:Fun.id () in
  Cpp_ir.Map.decl (children ())
