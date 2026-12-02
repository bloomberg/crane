(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What the passes that drop, propagate and inline locals ask of a
    statement: what it binds and assigns.  See [local_facts.mli]. *)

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
  | Structured_binding (_, xs, _) -> xs
  | For_range (x, _, _) | If_declaration {name = x; _} | While_declaration {name = x; _} -> [x]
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

(* The view a pure operation reads through, where [e] is that read written
   as the operation's structured body: [*v] or [v[i]]. *)
let view_read (e : expr) : expr option =
  match e with
  | Mapped_operation (r, (Dereference v | Index (v, _)))
    when Base.Table.is_mapped_operation r && (Base.Mapping_operation.find r).purity = Base.Mapping_operation.Pure ->
    Some v
  | _ -> None

(* The variable a statement assigns, and the value: [x = e;] in any of its
   forms, or a mapping's store [%a0 = %a1] on a local that scalar
   replacement left ({!Erasure.drop_local_derefs}). *)
let store (s : stmt) : (Id.t * expr) option =
  match s with
  | Bind_variable (x, Existing, e)
  | Assign (Local x, e)
  | Expression (Binary (Assign, Local x, e) | Mapped_operation (_, Binary (Assign, Local x, e))) ->
    Some (x, e)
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

(* The type of each variable of a body of [signature] declared once only, a
   parameter included, at a type said where it is declared. *)
let declared_types (signature : phase Cpp_ir.Decl.signature) (body : stmt list) : Cpp_ir.Lowered.Type.t Id.Map.t =
  let types = Hashtbl.create 16 in
  List.iter (fun (x, t) -> Hashtbl.add types x (Some t)) signature.params;
  let rec visitor : phase Cpp_ir.Children.visitor = {expr; stmt; type_ = ignore}
  and expr (e : expr) =
    (match e with
     | Lambda l -> List.iter (fun (_, x) -> Option.iter (fun x -> Hashtbl.add types x None) x) l.params
     | _ -> ());
    Cpp_ir.Children.expr visitor e
  and stmt (s : stmt) =
    (match s with
     | Bind_variable (x, Declare (t, _), _) | Declare (x, t, _) | Declare_value_initialized (x, t) ->
       Hashtbl.add types x (Some t)
     | _ -> List.iter (fun x -> Hashtbl.add types x None) (Cpp_ir.Variables.declared_here s @ bound_otherwise s));
    Cpp_ir.Children.stmt visitor s
  in
  List.iter stmt body;
  Hashtbl.fold
    (fun x _ acc -> match Hashtbl.find_all types x with [Some t] -> Id.Map.add x t acc | _ -> acc)
    types Id.Map.empty
