(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A loop written in the shape its test and its updates have.  See
    [loop_shape.mli]. *)

open Names
module V = Cpp_ir.Variables

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t

(* Whether [ss] hold a [break] or [continue] of the loop they are in:
   [jump] is asked of each statement outside a nested loop (and, for a
   [break], a nested switch). *)
let jumps (jump : stmt -> bool) (ss : stmt list) =
  let exception Found in
  let rec visitor : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr = ignore; stmt; type_ = ignore}
  and stmt (s : stmt) =
    if jump s then raise_notrace Found;
    match s with While _ | For_range _ -> () | s -> Cpp_ir.Children.stmt visitor s
  in
  match List.iter stmt ss with () -> false | exception Found -> true

let breaks = jumps (function Break -> true | _ -> false)
let leaves = jumps (function Break | Continue -> true | _ -> false)

(* Whether no path through [ss] falls through: each ends with a [return] or
   a [throw]. *)
let rec ends (ss : stmt list) =
  match List.rev ss with
  | (Return _ | Throw _) :: _ -> true
  | If {then_; else_; _} :: _ -> ends then_ && ends else_
  | Block ss :: _ -> ends ss
  | Match (_, branches, default) :: _ ->
    List.for_all (fun (b : _ Cpp_ir.Stmt.Match.branch) -> ends b.body) branches
    && (match default with Some d -> ends d | None -> true)
  | Custom_match m :: _ -> List.for_all (fun (b : _ Cpp_ir.Stmt.Custom_match.branch) -> ends b.body) m.branches
  | _ -> false

(* Statements that end the function wherever they run, jumping nowhere in
   the loop. *)
let exits (ss : stmt list) = ends ss && not (leaves ss)

(* The negation of [c]: written plainly where it can be
   ({!Branch_tails.negation}). *)
let negation (c : expr) : expr = match Branch_tails.negation c with Some c -> c | None -> Unary (Not, c)

(* How [ss], a branch leaving a loop, leaves it: the statements it runs,
   and whether it then falls out of the loop, by a [break] it ends with,
   rather than ending the function. *)
let exit_of (ss : stmt list) : (stmt list * bool) option =
  if exits ss then Some (ss, false)
  else
    match List.rev ss with
    | Break :: rev when not (leaves rev || ends rev) -> Some (List.rev rev, true)
    | _ -> None

(* The loop [while (true) { body }] testing where it starts, followed by
   the statements it leaves by, and whether those fall through to what
   follows the loop; [None] where [body] does not open with its one exit. *)
let guarded (body : stmt list) : (stmt list * bool) option =
  match body with
  | If {condition; then_; else_ = []} :: rest when not (breaks rest) ->
    Option.map (fun (x, falls) -> ((While (negation condition, rest) : stmt) :: x, falls)) (exit_of then_)
  | [If {condition; then_; else_}] -> (
    match (exit_of then_, exit_of else_) with
    | None, Some (x, falls) when not (breaks then_) -> Some ((While (condition, then_) : stmt) :: x, falls)
    | Some (x, falls), None when not (breaks else_) -> Some ((While (negation condition, else_) : stmt) :: x, falls)
    | _ -> None )
  | _ -> None

(* How many times [ss] read [x]. *)
let reads x (ss : stmt list) =
  List.length (List.filter (Id.equal x) (List.concat_map V.free_in_stmt ss))

(* The turn [body] with each local read only as a loop variable's next value
   computed where it is read. *)
let rec next_values (body : stmt list) : stmt list =
  match body with
  | [] -> []
  | (Bind_variable (k, (Declare _ | Declare_deduced _), e) as s) :: rest when V.pure e -> (
    (* [rest] split at the update [x = k;]. *)
    let rec split before : stmt list -> _ = function
      | Bind_variable (x, Existing, Local k') :: after when Id.equal k k' -> Some (List.rev before, x, after)
      | s :: after -> split (s :: before) after
      | [] -> None
    in
    match split [] rest with
    | Some (between, x, after)
      when reads k rest = 1 && Id.Set.is_empty (Id.Set.inter (V.assigned between) (Id.Set.of_list (V.free_in_expr e))) ->
      next_values (between @ (Bind_variable (x, Existing, e) :: after))
    | _ -> s :: next_values rest )
  | s :: rest -> s :: next_values rest

let rec stmts (ss : stmt list) : stmt list =
  match ss with
  | [] -> []
  | While (Literal (Bool true), body) :: rest -> (
    let body = stmts body in
    match guarded body with
    | Some (While (c, body) :: exit, falls) -> ((While (c, next_values body) : stmt) :: exit) @ if falls then stmts rest else []
    | _ -> While (Literal (Bool true), next_values body) :: stmts rest )
  | While (c, body) :: rest -> While (c, next_values (stmts body)) :: stmts rest
  | s :: rest -> stmt s :: stmts rest

and stmt s = Cpp_ir.Map.stmt (children ()) s
and expr e = Cpp_ir.Map.expr (children ()) e
and children () = Cpp_ir.Map.make ~stmts ~expr ~stmt ~type_:Fun.id ()

let transform_decl d = Cpp_ir.Map.decl (children ()) d
