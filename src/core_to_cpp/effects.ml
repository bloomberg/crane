(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Monadic effects: [ret] and [bind] of a monad mapped to an effect
    ({!Core_plan.Effects}), sequenced as statements in sequential mode and kept
    as interaction-tree constructors in reified mode.  One of the modules
    lowering Core bodies to CppIR that {!Lower_expr} drives. *)

open Base.Common
open Names
open Base.Core_util
open Base.Table
open Util
open Lowering_state
open Base.Type_util
open Knot

(** [ret] of an effect monad, the global [use] (at [r]) applied to [a1 :: l],
    in expression position: the returned value in sequential mode, an
    [ITree<R>::ret] in reified mode. *)
let gen_return_expr cx (slot : Slot.slot) env ~r ~use ~a1 ~l : Cpp_ir.Lowered.Expr.t =
  let ret = slot.Slot.ret in
  let ret_tys = Base.Core_util.written_type_args use in
  if not (Monadic.is_sequential_effect cx Core_plan.Effects.Return use) then begin
    (* Reified mode: Ret produces ITree<R>::ret(value). Don't strip it. *)
    let t = Base.Common.last (a1 :: l) in
    match t with
    | Core.Expr.Global {callee = g; _} when is_ghost g ->
      Monadic.mk_itree_ret Void []
    | _ ->
      let inner = (gen_expr_typed cx (Slot.at ~ret ()) env t).expr in
      (* The result type is the type argument written for the variable the
         returned value is at: [Ret : forall E R, R -> itree E R].  One
         extraction could not read says nothing. *)
      let r_cpp =
        let value_var =
          match List.rev (Base.Type_util.core_value_domains (find_type r)) with
          | Core.Type.Variable {variable = j; _} :: _ -> Some j
          | _ -> None
        in
        match Option.bind value_var (Base.Core_util.Var_types.find_tvar ret_tys) with
        | Some r_core when not (Base.Core_util.is_erased_type r_core) -> Types.cpp_of_core cx env r_core
        | _ -> Void
      in
      Monadic.mk_itree_ret r_cpp [inner]
  end
  else begin
    let t = Base.Common.last (a1 :: l) in
    (gen_expr_typed cx (Slot.at ~ret ()) env t).expr
  end

(** [bind] of an effect monad in sequential mode, the application [a], in
    expression position: an immediately invoked lambda over the statements
    that sequence it. *)
let gen_bind_expr cx (slot : Slot.slot) env (a : Core.Expr.t) : Cpp_ir.Lowered.Expr.t =
  let ret = slot.Slot.ret in
  (* Sequential mode: bind in expression context (e.g., nested inside
     another expression). Wrap in IIFE so gen_stmts can sequentialize. *)
  with_escape_analysis cx ~ret (fun ret -> with_region cx ~ret a (fun () ->
    Match_types.value_iife cx env (Core_plan.Query.infer_core_body_type a) (fun into -> gen_stmts cx (Slot.at ~ret ()) env (Destination.Return into) a) ) )

(** [bind_action_result_ty use] -- the result type of the action of the
    [bind] [use]: the argument written for the variable the continuation
    takes, [A] in [bind : forall A B, M A -> (A -> M B) -> M B].  One
    extraction could not read ({!Rocq_to_core.Extraction.observe_type_arg}:
    a type constructor such as an HKT carrier) says nothing. *)
let bind_action_result_ty (use : Core.Global_use.t) =
  let r = use.callee in
  let bind_tys = Base.Core_util.written_type_args use in
  match List.rev (Base.Type_util.core_value_domains (find_type r)) with
  | Core.Type.Arrow {parameter = Core.Type.Variable {variable = j; _}; _} :: _ -> (
    match Base.Core_util.Var_types.find_tvar bind_tys j with
    | Some t when not (Base.Core_util.is_erased_type t) -> Some t
    | _ -> None )
  | _ -> None

(** [bind_action_ret cx env ~ret use] -- the return type the action of the
    sequential [bind] [use] is generated under, [ret] the one in force: the
    action's [ret]s return its result, not the enclosing body's (a
    conditional of two actions is a lambda invoked in place returning it,
    though the body may return nothing).  {!Position_plan} plans the
    action's coercions under the same type. *)
let bind_action_ret cx env ~ret use =
  match bind_action_result_ty use with
  | Some t when not (core_type_is_unit t) -> (
    match Types.cpp_of_core cx env t with
    | c when Cpp_ir.Types.exists Cpp_ir.Types.prints_as_any c -> ret
    | c -> Some c )
  | _ -> ret

(** The binder and the body of the continuation [f] of a [bind]: its one
    parameter, whatever functions its result is made of. *)
let continuation : Core.Expr.t -> (Core.Binder_name.t * Core.Type.t) list * Core.Expr.t = function
  | Core.Expr.Lambda {parameter; parameter_type; body} -> ([(parameter, parameter_type)], body)
  | f -> ([], f)

(** [run_for_nothing cx env use f] -- where the action of the sequential
    [bind] [use] with the continuation [f] answers what is known without it,
    [unit] or nothing: it is run as statements, their value discarded, under
    the return type given.  [None] where the answer is bound. *)
let run_for_nothing cx env use f =
  let answer =
    match fst (continuation f) with
    | (_, t) :: _ -> Some t
    | [] -> bind_action_result_ty use
  in
  match answer with
  | None -> if fst (continuation f) = [] then Some None else None
  | Some t -> (
    match Types.cpp_of_core cx env t with
    | Void | Obligation Unresolved_type -> Some None
    | c -> if core_type_is_unit t then Some (Some c) else None )

(** Whether the continuation [f] of a [bind] is the monad's [ret]: the
    [bind] is its action. *)
let returns_answer cx = function
  | Core.Expr.Global use -> Monadic.is_effect cx Core_plan.Effects.Return use
  | _ -> false

(** The type the value of the action [a] of a [bind] into [f] is lowered
    against: none, but for an action answering a [ty true] coerced to one
    answering a [nat], which answers a box, opened at the type it is bound
    at. *)
let bind_action_position cx env a f =
  match ((a : Core.Expr.t), fst (continuation f)) with
  | Coerce _, (_, t) :: _ -> Some (Types.cpp_of_core cx env t)
  | _ -> None

(** The action of a [bind], lowered: statements run for nothing
    ({!run_for_nothing}), or the value it answers. *)
type action =
  | Run of Cpp_ir.Lowered.Stmt.t list
  | Answer of Cpp_ir.Typed.t

(** The type a definition applied in the action [a] declares its answer at. *)
let declared_answer (a : Core.Expr.t) =
  let callee : Core.Expr.t -> _ = function
    | Apply {callee = Global use; _} | Global use -> Some use.callee
    | _ -> None
  in
  match Option.bind (callee a) (fun r -> try Some (Base.Table.find_type r) with Not_found -> None) with
  | Some ty -> (
    match Base.Type_util.resolve_meta (core_codomain ty) with
    | Global_app {type_arguments = _ :: _ as args; _} -> Some (CList.last args)
    | _ -> None )
  | None -> None

(** [bind] of an effect monad, the global [use] applied to
    [a1 :: a2 :: l], in statement position ending in [k]: the action's
    statements, its result bound for the continuation in sequential mode, the
    [bind] call as an expression in reified mode. *)
let gen_bind_stmts cx (slot : Slot.slot) env (k : Destination.t) (ast : Core.Expr.t) ~use ~a1 ~a2
  ~l : Cpp_ir.Lowered.Stmt.t list =
  let ret = slot.Slot.ret in
  (* Reified mode: bind is a real function call, not desugared. *)
  if not (Monadic.is_sequential_effect cx Core_plan.Effects.Bind use) then
    Destination.finish_inlined cx k (Knot.gen_expr_typed cx (Slot.at ~ret ~slot ()) env ast)
  else begin
    (* Sequential mode: desugar bind into sequential statements. *)
    let a_core, f = Base.Common.last_two (a1 :: a2 :: l) in
    if returns_answer cx f then gen_stmts cx (Slot.at ~ret ~slot ()) env k a_core
    else
    let answered () =
    let expected_ty = bind_action_position cx env a_core f in
    let action = Knot.gen_expr_typed cx (Slot.at ~ret:(bind_action_ret cx env ~ret use) ?expected_ty ()) env a_core in
    (* Run in place, the action yields its result: the monad's last type
       argument. *)
    let rec value_type (t : Core.Type.t) =
      (* An action is no function: an arrow left is a type binder. *)
      match Base.Type_util.resolve_meta t with
      | Arrow {parameter; result} when Base.Core_util.is_erased_type parameter -> value_type result
      | t -> t
    in
    match Option.map value_type (Typed_checks.core_type_of cx a_core) with
      | Some (Global_app {type_arguments = _ :: _ as args; _}) ->
        let ty = Typed_checks.core_value_type cx env (Some (CList.last args)) in
        (* A definition's answer has its arrows grouped as its type writes
           them: [gen : A -> M (nat -> A)] at a function [A] answers a
           function that answers one. *)
        let ty : Cpp_ir.Lowered.Value_type.t =
          match (ty, declared_answer a_core) with
          (* The index an event's constructor gives its family ([Call k], of
             [callE A B B]) is a variable of the constructor's. *)
          | Typed t, _ when not (Types.names_only_scoped_tvars cx t) -> Cpp_ir.Typed.unannotated
          | Typed t, Some d -> Typed (Types.spell_as_declared d t)
          | _ -> ty
        in
        Cpp_ir.Typed.v ~ty action.expr
      | _ -> action
    in
    (* Generated in the action's own scope, before the continuation's
       parameter is bound. *)
    let action =
      match run_for_nothing cx env use f with
      | Some ret ->
        Run (Cpp_build.run_apart (Cpp_build.without_empty_blocks (gen_stmts cx (Slot.at ~ret ()) env Destination.Discard a_core)))
      | None -> Answer (answered ())
    in
    let ids', f = continuation f in
  let ids, env =
    push_vars'
      (List.map (fun (x, ty) -> (cpp_id_of_id (id_of_binder_name x), ty)) ids')
      env
  in
  Binders.push_binders cx env ids;
  let bound_by_bind env = core_binder cx ~site:(Binding (Core.Global_use.occurrence use)) env 1 in
  (* Where a machine resumes at the continuation's parameter, which of
     what its frame keeps the save moves is the plan's, as at a let. *)
  ( match (ids, Ownership_ir.Region.save_moves cx.ctx.lexical.move_plan (Core.Global_use.occurrence use)) with
  | _ :: _, Some moved -> Option.iter (fun b -> Ownership_ir.Region.Frame_save.record b moved) (bound_by_bind env)
  | _ -> () );
  (
  match (ids, action) with
  | _, Run ran ->
    (* A read of the binder is the [tt] it stands for ({!Expr.gen_form}). *)
    ran @ gen_stmts cx (Slot.at ~ret ~slot ()) env k f
  | (x, core_ty) :: _, Answer action -> begin
      let ty = Types.cpp_of_core cx env core_ty in
      (* A method's own variables are unknown to Core in an instance's body:
         what it binds is of the type its value has. *)
      let ty =
        match (resolve_meta core_ty, action.ty) with
        | Core.Type.Unknown, Typed t when t <> Void -> t
        | _ -> ty
      in
      let a = action.expr in
      match Cpp_build.extract_block_template a with
      | Some (ref, tmpl, args, tys) ->
        (Foreign_block
          { custom = ref;
            template = tmpl;
            result = x;
            result_type = ty;
            values = args;
            type_args = tys;
            binder = bound_by_bind env } : Cpp_ir.Lowered.Stmt.t)
        :: gen_stmts cx (Slot.at ~ret ~slot ()) env k f
      | None ->
        let body = gen_stmts cx (Slot.at ~ret ~slot ()) env k f in
        (* A variable the continuation returns as it is is declared at the
           type the function returns, where that is the same type written
           through an alias: [STArray node], not the [STArray (nat * nat)]
           the action's value was inferred at. *)
        let ty =
          match (ret, List.rev body) with
          | Some r, Return (Some (Local y | Move (Local y))) :: _ when Names.Id.equal x y ->
            let al = Coerce.aliases_in cx in
            (* the result an erased tree is written as, [%t1] *)
            let rec result (t : Cpp_ir.Lowered.Type.t) =
              match t with
              | Entity_application (g, xs, _) -> (
                match Option.bind (Base.Type_util.spelled_as_argument g) (List.nth_opt xs) with
                | Some t -> result t
                | None -> t )
              | t -> t
            in
            let r = result r in
            let r' = Coerce.normal al r and ty' = Coerce.normal al ty in
            if r <> ty && (r' = ty' || Base.Type_util.cpp_ty_eq r' ty') then r
            else ty
          | _ -> ty
        in
        let a =
          match (action.ty, ty) with
          | Typed (Function _), Function _ -> Coerce.into_slot ~origin:Rg action (Exactly ty)
          | _ -> (
            (* An answer of a type computed from a value ([ty true]) comes
               boxed. *)
            match Coerce.decide cx action.ty (Exactly ty) with
            | Some p when not (Coerce.implicit ~al:(Coerce.aliases_in cx) action.ty p) ->
              Coerce.coerce cx ~value:action ~into:ty action.expr
            | _ -> Typed_checks.agreement cx ~site:"bind result" action (Exactly ty); a )
        in
        (Cpp_ir.Typed.bind ?binder:(bound_by_bind env) (x) (ty) (a) : Cpp_ir.Lowered.Stmt.t) :: body
    end
  | [], Answer action ->
    (* A continuation named rather than written: the answer is bound to a
       temporary, and it is applied to it. *)
    let ty = Option.get (bind_action_result_ty use) in
    let cpp_ty = Types.cpp_of_core cx env ty in
    let temp_id = Id.of_string "_bind_result" in
    let f_typed = Knot.gen_expr_typed cx (Slot.at ~ret ()) env f in
    (* The continuation is the temporary's one reader. *)
    let result : Cpp_ir.Lowered.Expr.t =
      if Ownership_ir.Region.worth_moving ty then Move (Local temp_id) else Local temp_id
    in
    let app = Cpp_ir.Build.call f_typed.expr [result] in
    Typed_checks.agreement cx ~site:"bind temporary" action (Exactly cpp_ty);
    [ Cpp_ir.Typed.bind (temp_id) (cpp_ty) (action.expr);
      Destination.finish cx k
        (Cpp_ir.Typed.v ~ty:(Option.default Cpp_ir.Typed.unannotated (Cpp_ir.Typed.applied f_typed.ty 1)) app) ] )
  end

(** [ret] of an effect monad, [use] applied to [a1 :: l], in statement
    position ending in [k]: [k] of the returned value (a bare [return;] in a
    function returning [void]) in sequential mode, [k] of the whole term
    lowered as an [ITree<R>::ret] in reified mode. *)
let gen_return_stmts cx (slot : Slot.slot) env (k : Destination.t) (ast : Core.Expr.t) ~use ~a1 ~l :
  Cpp_ir.Lowered.Stmt.t list =
  let ret = slot.Slot.ret in
  if not (Monadic.is_sequential_effect cx Core_plan.Effects.Return use) then begin
    (* Reified mode: Ret is a constructor call, not desugared. *)
    Destination.finish_inlined cx k (Knot.gen_expr_typed cx (Slot.at ~ret ~slot ()) env ast)
  end
  else begin
    (* Sequential mode: eliminate Ret, just use the value. *)
    let t = Base.Common.last (a1 :: l) in
    if ret = Some Cpp_ir.Type.Void then
      (* Void-returning function: discard the value and return. *)
      [Return None]
    else
      let unit_value =
        match Typed_checks.core_type_of cx t with Some ty -> core_type_is_unit ty | None -> false
      in
      let value = Knot.gen_expr_typed cx (Slot.at ~ret ?expected_ty:(ret) ()) env t in
      (* A computed [unit] may come out as a call returning [void], which no
         other [return] of the body, answering [tt], would agree with: the
         value says nothing, so it is discarded as above. *)
      let value =
        match (value.expr, value.ty) with
        | (Local _ | Entity _ | Enum_value _), _ -> value
        | _ when unit_value -> Cpp_ir.Typed.v ~ty:value.ty (Monadic.mk_tt_expr ())
        | _ -> value
      in
      match (k, ret, value.ty) with
      | Destination.Return _, Some into, Typed from when Coerce.refined_index ~from ~into ->
        [Coerce.return_at_index ~from ~into value.expr]
      | _ -> [Destination.finish cx k value]
  end
