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
    match s with While _ | While_declaration _ | For_range _ -> () | s -> Cpp_ir.Children.stmt visitor s
  in
  match List.iter stmt ss with () -> false | exception Found -> true

let breaks = jumps (function Break -> true | _ -> false)
let leaves = jumps (function Break | Continue -> true | _ -> false)

(* Whether no path through [ss] falls through: each ends with a [return] or
   a [throw]. *)
let rec ends (ss : stmt list) =
  match List.rev ss with
  | (Return _ | Throw _ | Throw_value _) :: _ -> true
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

type branch = Cpp_ir.Lowered.phase Cpp_ir.Stmt.Match.branch

(* The name of the pointer to the alternative of [b] a loop tests for: the
   constructor's initial, fresh for [avoid]. *)
let alternative_name avoid (b : branch) =
  let rec ctor (t : Cpp_ir.Lowered.Type.t) =
    match t with
    | Member (_, id) | Named (id, _) -> Id.to_string id
    | External (s, _) -> s
    | In_namespace (_, t) | Const t -> ctor t
    | _ -> "alt"
  in
  let name = match ctor b.ctor_type with "" -> "alt" | s -> String.make 1 (Char.lowercase_ascii s.[0]) in
  Base.Common.rename_id (Id.of_string name) avoid

(* The loop that runs [b] while [scrut] holds its alternative: [while (const
   auto *c = std::get_if<C>(&p->v())) { const auto &[fields] = *c; body }].
   [None] where the scrutinee is not a variant read through a local or the
   receiver, or [b] binds its alternative whole rather than its fields. *)
let alternative_loop (scrut : Cpp_ir.Lowered.phase Cpp_ir.Stmt.Match.scrutinee) (b : branch) : stmt option =
  match (Cpp_ir.Stmt.Match.variant scrut, b.field_bindings, b.var) with
  | Some variant, ([] as fields), None | Some variant, (_ :: _ as fields), _ when not scrut.flat ->
    let b = {b with var = None; field_bindings = fields} in
    let c =
      let s : stmt = Match (scrut, [b], None) in
      alternative_name (Id.Set.of_list (V.free_in_stmt s @ V.declared [s])) b
    in
    let pointee : Cpp_ir.Lowered.Type.t = if scrut.owned then Auto else Const Auto in
    let alternative : Cpp_ir.Lowered.phase Cpp_ir.Stmt.Match.scrutinee =
      {expr = Dereference (Local c); access = Dot; owned = scrut.owned; flat = true}
    in
    Some
      (While_declaration
         { name = c;
           type_ = Pointer pointee;
           init = Variant_get_if (b.ctor_type, Unary (Address_of, variant));
           body = [Match (alternative, [b], None)] })
  | _ -> None

(* Whether [b] reads none of what it binds. *)
let binds_nothing (b : branch) =
  let read = V.free_in_body b.body in
  b.extra_conditions = []
  && List.for_all (fun (f : _ Cpp_ir.Stmt.Match.field_binding) -> not (V.mem f.name read)) b.field_bindings
  && match (b.field_bindings, b.var) with [], Some x -> not (V.mem x read) | _ -> true

(* The loop [while (true) { body }] testing where it starts, followed by
   the statements it leaves by, and whether those fall through to what
   follows the loop; [None] where [body] does not open with its one exit.
   A match of two constructors one of which leaves the loop, reading none of
   what it binds, loops while the scrutinee holds the other
   ({!alternative_loop}). *)
let guarded (body : stmt list) : (stmt list * bool) option =
  match body with
  | [Match (scrut, ([b1; b2] as branches), None)] when List.for_all (fun (b : branch) -> b.extra_conditions = []) branches
    -> (
    let loop (exit : branch) (b : branch) =
      match (exit_of exit.body, alternative_loop scrut b) with
      | Some (x, falls), Some w when binds_nothing exit && not (breaks b.body) -> Some (w :: x, falls)
      | _ -> None
    in
    match loop b1 b2 with Some l -> Some l | None -> loop b2 b1 )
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

(* Whether [ss] move out of [x], anywhere. *)
let moves x (ss : stmt list) =
  let exception Found in
  let rec visitor : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr; stmt = (fun s -> Cpp_ir.Children.stmt visitor s); type_ = ignore}
  and expr (e : expr) =
    (match e with Move (Local y) when Id.equal x y -> raise_notrace Found | _ -> ());
    Cpp_ir.Children.expr visitor e
  in
  match List.iter (Cpp_ir.Children.stmt visitor) ss with () -> false | exception Found -> true

(* Whether [ss] may leave before their end: a [return], a [throw], a
   [break] or a [continue] anywhere in them. *)
let may_leave (ss : stmt list) =
  let exception Found in
  let rec visitor : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr = ignore; stmt; type_ = ignore}
  and stmt (s : stmt) =
    match s with Return _ | Throw _ | Throw_value _ | Break | Continue -> raise_notrace Found | s -> Cpp_ir.Children.stmt visitor s
  in
  match List.iter stmt ss with () -> false | exception Found -> true

(* [ss] with its statement [x = k;] -- in the list or a branch of it, not in
   a loop or a lambda -- replaced by [by x]. *)
let rec update k (by : Id.t -> stmt) (ss : stmt list) : (stmt list * Id.t) option =
  match ss with
  | [] -> None
  | s :: rest -> (
    match updated k by s with
    | Some (s, x) -> Some (s :: rest, x)
    | None -> Option.map (fun (rest, x) -> (s :: rest, x)) (update k by rest) )

and updated k by (s : stmt) : (stmt * Id.t) option =
  let first branches = List.find_map (fun (i, ss) -> Option.map (fun r -> (i, r)) (update k by ss)) (List.mapi (fun i ss -> (i, ss)) branches) in
  match s with
  | Bind_variable (x, Existing, Local k') when Id.equal k k' -> Some (by x, x)
  | If i -> (
    match first [i.then_; i.else_] with
    | Some (0, (then_, x)) -> Some (If {i with then_}, x)
    | Some (_, (else_, x)) -> Some (If {i with else_}, x)
    | None -> None )
  | Block ss -> Option.map (fun (ss, x) -> ((Block ss : stmt), x)) (update k by ss)
  | Match (scrut, branches, default) -> (
    let bodies = List.map (fun (b : _ Cpp_ir.Stmt.Match.branch) -> b.body) branches @ (match default with Some d -> [d] | None -> []) in
    match first bodies with
    | Some (i, (body, x)) when i < List.length branches ->
      Some (Match (scrut, List.mapi (fun j (b : _ Cpp_ir.Stmt.Match.branch) -> if i = j then {b with body} else b) branches, default), x)
    | Some (_, (d, x)) -> Some (Match (scrut, branches, Some d), x)
    | None -> None )
  | _ -> None

(* [T k = e; rest], where [rest] reads [k] only in its one update [x = k;],
   is [rest] with that update [x = e;]: where [e] has no effect, nothing in
   [rest] but the update assigns, moves or redeclares what [e] reads, so that
   [e] has the same value there. *)
let next_value k e (rest : stmt list) : stmt list option =
  let reads_of_e = V.free_in_expr e in
  if not (V.pure e && reads k rest = 1) then None
  else
    match (update k (fun _ -> Block []) rest, update k (fun x -> Bind_variable (x, Existing, e)) rest) with
    | Some (without, x), Some (rest', _)
      when (not (Id.equal x k))
           && Id.Set.is_empty (Id.Set.inter (V.assigned without) (Id.Set.of_list reads_of_e))
           && (not (List.exists (fun y -> V.mem y (V.declared rest)) reads_of_e))
           && not (List.exists (fun y -> moves y rest) reads_of_e) ->
      Some rest'
    | _ -> None

(* [T k = e; between x = k; after], where [between] reads [k], is [x = e;
   between after], each reading [x] for [k]: [x] steps first.  Where [x] is
   of [k]'s type and holds [k]'s value wherever [k] is read -- [between]
   neither reads nor writes [x], [after] does not write it where it reads [k]
   -- every path through [between] reaches the update, nothing assigns or
   moves [k], and no lambda reads it. *)
let step_first types k t e (rest : stmt list) : stmt list option =
  let rec split before : stmt list -> _ = function
    | Bind_variable (x, Existing, Local k') :: after when Id.equal k k' -> Some (List.rev before, x, after)
    | s :: after -> split (s :: before) after
    | [] -> None
  in
  let rename (ss : stmt list) x =
    let rec fe (e : expr) : expr = match e with Local y when Id.equal y k -> Local x | _ -> Cpp_ir.Map.expr (m ()) e
    and fs (s : stmt) : stmt = Cpp_ir.Map.stmt (m ()) s
    and m () = Cpp_ir.Map.make ~expr:fe ~stmt:fs ~type_:Fun.id () in
    List.map fs ss
  in
  let same_type x = match Id.Map.find_opt x types with Some t' -> (try t = t' with Invalid_argument _ -> false) | None -> false in
  match (t : Cpp_ir.Lowered.Type.t), split [] rest with
  | (Reference _ | Const _ | Auto), _ | _, None -> None
  | _, Some (between, x, after) ->
    if (not (Id.equal x k)) && same_type x
       && (not (may_leave between))
       && (not (V.mem x (List.concat_map V.free_in_stmt between @ V.declared (between @ after))))
       && (reads k after = 0 || not (Id.Set.mem x (V.assigned after)))
       && (not (Id.Set.mem k (V.assigned rest)))
       && (not (moves k rest))
       && not (V.read_in_lambda k rest)
    then Some ((Bind_variable (x, Existing, e) : stmt) :: rename (between @ after) x)
    else None

(* The turn [body] with each local read only as a loop variable's next value
   computed where it is read, and each local holding a loop variable's next
   value, read before the update, the variable stepped first. *)
let rec next_values types (body : stmt list) : stmt list =
  match body with
  | [] -> []
  | (Bind_variable (k, (Declare (t, _) | Declare_deduced (Typed t, _)), e) as s) :: rest -> (
    match next_value k e rest with
    | Some rest -> next_values types rest
    | None -> (
      match step_first types k t e rest with
      | Some body -> next_values types body
      | None -> s :: next_values types rest ) )
  | s :: rest -> s :: next_values types rest

(* Whether [ss] end with a [continue]. *)
let continues (ss : stmt list) = match List.rev ss with Continue :: _ -> true | _ -> false

(* Whether [a] and [b] end with the same statement. *)
let same_last (a : stmt list) (b : stmt list) =
  match (List.rev a, List.rev b) with x :: _, y :: _ -> (try x = y with Invalid_argument _ -> false) | _ -> false

(* [ss], statements a turn of a loop ends with, without the [continue]s
   ending it: an [if] whose [then] branch ends with [continue], followed by
   the rest of the turn, holds the rest as its [else] branch, where the two
   end alike ({!Branch_tails.hoist_common_suffixes} then writes that once
   after the [if]). *)
let rec turn_end (ss : stmt list) : stmt list =
  match ss with
  | [] -> []
  | [Continue] -> []
  | [If i] -> [If {i with then_ = turn_end i.then_; else_ = turn_end i.else_}]
  | [Block b] -> [Block (turn_end b)]
  | [Match (scrut, branches, default)] ->
    [Match (scrut, List.map (fun (b : branch) -> {b with body = turn_end b.body}) branches, Option.map turn_end default)]
  | If ({else_ = []; _} as i) :: (_ :: _ as rest)
    when continues i.then_ && same_last (turn_end i.then_) (turn_end rest) ->
    turn_end [If {i with else_ = rest}]
  | s :: rest -> s :: turn_end rest

(* A turn of a loop: {!next_values}, then {!turn_end}. *)
let turn types body = turn_end (next_values types body)

let rec stmts types (ss : stmt list) : stmt list =
  let go = stmts types in
  match ss with
  | [] -> []
  | While (Literal (Bool true), body) :: rest -> (
    let body = go body in
    match guarded body with
    | Some (While (c, body) :: exit, falls) -> ((While (c, turn types body) : stmt) :: exit) @ if falls then go rest else []
    | Some ((While_declaration ({body = [Match (a, [b], None)]; _} as w) : stmt) :: exit, falls) ->
      ((While_declaration {w with body = [Match (a, [{b with body = turn types b.body}], None)]} : stmt) :: exit)
      @ if falls then go rest else []
    | _ -> While (Literal (Bool true), turn types body) :: go rest )
  | While (c, body) :: rest -> While (c, turn types (go body)) :: go rest
  | s :: rest -> stmt types s :: go rest

and stmt types s = Cpp_ir.Map.stmt (children types) s
and expr types e = Cpp_ir.Map.expr (children types) e
and children types = Cpp_ir.Map.make ~stmts:(stmts types) ~expr:(expr types) ~stmt:(stmt types) ~type_:Fun.id ()

(* Each body with the types its variables are declared at, then whatever no
   function body holds. *)
let transform_decl d =
  Cpp_ir.Map.decl (children Id.Map.empty)
    (Cpp_ir.Decl.map_bodies (fun signature body -> stmts (Local_facts.declared_types signature body) body) d)
