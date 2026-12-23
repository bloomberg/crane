(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A local lambda whose answer nothing reads answers nothing.  See
    [unread_answers.mli]. *)

open Names
module Map = Cpp_ir.Map

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t

(* [e] itself, not what marks where it comes from. *)
let rec bare (e : expr) = match e with Mapped_operation (_, e) -> bare e | e -> e

(* Whether [x] is used in [ss], and only as the statement [x(..);]. *)
let only_performed x (ss : stmt list) =
  let performed = ref 0 and used = ref 0 in
  let rec visitor : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr; stmt; type_ = ignore}
  and expr (e : expr) =
    ( match e with
    | Local y when Id.equal x y -> incr used
    | _ -> () );
    Cpp_ir.Children.expr visitor e
  and stmt (s : stmt) =
    ( match s with
    | Expression e -> (
      match bare e with
      | Call (_, f, _) -> ( match bare f with Local y when Id.equal x y -> incr performed | _ -> () )
      | _ -> () )
    | _ -> () );
    Cpp_ir.Children.stmt visitor s
  in
  List.iter stmt ss;
  !performed > 0 && !performed = !used && not (Id.Set.mem x (Cpp_ir.Variables.assigned ss))

(* Whether [e] is [tt], as its mapping writes it. *)
let is_tt : expr -> bool = function
  | Mapped_operation ((GlobRef.ConstructRef _ as r), _) | Foreign (_, {custom = GlobRef.ConstructRef _ as r; _}) -> Base.Table.is_tt_constructor r
  | _ -> false

(* Whether evaluating [e] does nothing: [tt], or what is pure. *)
let runs_nothing (e : expr) : bool = is_tt e || Cpp_ir.Variables.pure e

exception Answers

(* What a [return e;] evaluates, as statements, where a call of [e]'s kind is
   one. *)
let evaluated (e : expr) : stmt list =
  if runs_nothing e then []
  else match bare e with Call _ | Method_call _ -> [Expression e] | _ -> raise_notrace Answers

(* [ss], a lambda's body, its [return]s without their values. *)
let unanswered fx (ss : stmt list) : stmt list =
  let rec stmts (ss : stmt list) : stmt list =
    List.concat_map
      (fun (s : stmt) : stmt list ->
        match s with
        | Return (Some (Abort _)) -> [s]
        | Return (Some e) -> evaluated e @ [Return None]
        | s -> [Map.stmt (Map.make ~stmts ~expr:Fun.id ~stmt:Fun.id ~type_:Fun.id ()) s] )
      ss
  in
  Branch_tails.drop_tail fx (stmts ss)

(* Whether [t] is [unit]: named, or written as its mapping does, the mappings
   being instantiated by now. *)
let is_unit (t : Cpp_ir.Lowered.Type.t) =
  match t with
  | External (s, []) -> (
    match Base.Table.resolve_unit_type () with
    | Some u when Base.Mapping_plan.is_type_head u -> String.equal s (String.trim (Base.Mapping_plan.type_text (Base.Mapping_plan.find u)))
    | _ -> false )
  | t -> Base.Type_util.is_cpp_unit_type t

(* Whether the lambda answers [unit]: it says so, or returns [tt] -- its
   [return]s are of one type.  An answer of another type is left: computing it
   is what the lambda is for, and without it a parameter may be only
   written. *)
let answers_unit (b : _ Cpp_ir.Stmt.Binding.t) (l : _ Cpp_ir.Expr.Lambda.t) =
  let says : Cpp_ir.Lowered.Type.t option =
    match b with Declare (Function (_, answer), _) -> Some answer | _ -> l.return_type
  in
  match says with
  | Some t -> is_unit t
  | None ->
    let found = ref false in
    let rec visitor : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr = ignore; stmt; type_ = ignore}
    and stmt (s : stmt) =
      (match s with Return (Some e) when is_tt e -> found := true | _ -> ());
      Cpp_ir.Children.stmt visitor s
    in
    List.iter stmt l.body;
    !found

(* The declaration of a local lambda that then answers [void]: its own type,
   or a function type answering [unit]. *)
let answering_nothing (b : _ Cpp_ir.Stmt.Binding.t) : _ Cpp_ir.Stmt.Binding.t option =
  match b with
  | Declare (Auto, _) | Declare_deduced _ -> Some b
  | Declare (Function (params, answer), binder) -> Some (Declare (Function (params, Void), binder))
  | _ -> None

(* Whether the lambda calls itself, by a parameter or the name it has. *)
let calls_itself : Cpp_ir.Expr.Local_fixpoint.t option -> bool = function
  | None | Some {encoding = Lowered; _} -> false
  | Some {encoding = Self_passing _ | Knot; _} -> true

let transform_decl (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
  let fx = Effects.of_decl d in
  let rec stmts (ss : stmt list) : stmt list =
    match ss with
    | [] -> []
    | (Bind_variable (x, b, Lambda l) as s) :: rest when answers_unit b l && (not (calls_itself l.fixpoint)) && only_performed x rest -> (
      match (answering_nothing b, unanswered fx l.body) with
      | Some b, body -> stmt (Bind_variable (x, b, Lambda {l with body; return_type = None}) : stmt) :: stmts rest
      | None, _ | (exception Answers) -> stmt s :: stmts rest )
    | s :: rest -> stmt s :: stmts rest
  and stmt (s : stmt) : stmt = Map.stmt (rw ()) s
  and expr (e : expr) : expr = Map.expr (rw ()) e
  and rw () = Map.make ~stmts ~expr ~stmt ~type_:Fun.id () in
  Map.decl (rw ()) d
