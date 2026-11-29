(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What the passes that drop, propagate and inline locals ask of a
    statement: what it binds and assigns, and whether an expression may have
    an effect.  See [local_facts.mli]. *)

open Names
open Cpp_ir.Grammar

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type phase = Cpp_ir.Lowered.phase

module Map = Cpp_ir.Map

(* What [s] itself binds other than by a declaration -- by reference, or at
   a type not said there: a structured binding's names, a range loop's
   variable, a match's bindings. *)
let bound_otherwise (s : stmt) : Id.t list =
  match s with
  | Structured_binding (xs, _) -> xs
  | For_range (x, _, _) | If_declaration {name = x; _} -> [x]
  | Match (_, branches, _) ->
    List.concat_map
      (fun (b : phase Match.branch) ->
        (match b.var with Some x -> [x] | None -> [])
        @ List.map (fun (f : phase Match.field_binding) -> f.name) b.field_bindings)
      branches
  | Custom_match m ->
    List.concat_map
      (fun (b : phase Custom_match.branch) -> List.map (fun (p : phase Custom_match.param) -> p.name) b.params)
      m.branches
  | _ -> []

(* The variable a statement assigns, and the value: [x = e;] in any of its
   forms, or a mapping's store [%a0 = %a1] on a local that scalar
   replacement left ({!drop_local_derefs}). *)
let store (s : stmt) : (Id.t * expr) option =
  match s with
  | Bind_variable (x, Existing, e) | Assign (Local x, e) | Expression (Binary (Assign, Local x, e)) -> Some (x, e)
  | Expression (Foreign (_, {pieces = [Value 0; Text t; Value 1]; values = [Local x; e]; _})) when String.trim t = "=" ->
    Some (x, e)
  | _ -> None

(* The variables [ss] assign, at any depth: {!Cpp_ir.Variables.assigned},
   and the mapping stores {!store} reads. *)
let assigned_in (ss : stmt list) =
  let acc = ref (Cpp_ir.Variables.assigned ss) in
  let rec v : phase Cpp_ir.Children.visitor =
    {expr = (fun e -> Cpp_ir.Children.expr v e); stmt = (fun s -> fs s); type_ = ignore}
  and fs (s : stmt) =
    (match store s with Some (x, _) -> acc := Id.Set.add x !acc | None -> ());
    Cpp_ir.Children.stmt v s
  in
  List.iter fs ss;
  !acc

(* Whether a call of [r] has no effect: a constructor, a pure mapped
   operation, a mapping's text whose type is no monadic action. *)
let pure_global r =
  match r with
  | GlobRef.ConstructRef _ -> true
  | _ when Base.Table.is_mapped_operation r -> (Base.Mapping_operation.find r).purity = Base.Mapping_operation.Pure
  | _ when Base.Table.is_custom r -> (
    match Base.Table.find_type r with
    | ty -> not (Base.Type_util.is_monadic_core_type (Base.Type_util.core_codomain ty))
    | exception Not_found -> Base.Table.is_inline_custom r )
  | _ -> false

(* Whether evaluating [e] has no effect: it calls no function but a
   constructor (or its factory) or a {!pure_global}, and runs no lambda. *)
let rec effect_free (e : expr) =
  let here =
    match e with
    | Call ({constructs = Some _; _}, _, _) -> true
    | Call (_, Entity (r, _, _), _) -> pure_global r
    | Foreign (Call, f) -> pure_global f.custom
    (* A pure operation's body calls only what the mapping names. *)
    | Mapped_operation (r, _) when pure_global r -> true
    | Mapped_operation _ -> false
    | Call _ | Lambda _ | Foreign _ -> false
    | _ -> true
  in
  here
  &&
  let ok = ref true in
  Cpp_ir.Subterms.expr ~expr:(fun e -> if not (effect_free e) then ok := false) ~stmts:(fun _ -> ok := false) e;
  !ok

(* [e] with its one read of [x] rewritten: see [local_facts.mli]. *)
let rec rewrite_read ~beside ~at x (e : expr) : expr option =
  match at e with
  | Some _ as rewritten -> rewritten
  | None when (match e with Local _ -> true | _ -> not (Cpp_ir.Variables.evaluates_operands e)) -> None
  | None ->
    let found = ref false and ok = ref true in
    let child (c : expr) =
      if not !ok then c
      else if not (Cpp_ir.Variables.mentions x c) then (
        if not (beside c) then ok := false;
        c )
      else if !found then (
        ok := false;
        c )
      else
        match rewrite_read ~beside ~at x c with
        | Some c' ->
          found := true;
          c'
        | None ->
          ok := false;
          c
    in
    let e' = Map.expr (Map.make ~expr:child ~stmt:Fun.id ~type_:Fun.id ()) e in
    if !found && !ok then Some e' else None
