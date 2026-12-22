(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A recursion whose frames would save nothing, lowered to a tail loop that
    counts its pending continuations.

    Where every call that is not a tail call is [T x = f(args); return k(x);]
    for one and the same [k] reading nothing but [x] -- [S (length l)] --
    each frame of the machine {!Frame.transform_nontail} makes would be empty
    and resume alike: the stack would hold only a count of them.  The
    recursion is then a tail loop counting the calls it leaves pending, and a
    base case [return b;] applies [k] to [b] once per pending call:

    {v
    std::size_t _pending = 0;
    while (true) {
      if (base) { T _result = b; while (_pending != 0) { _result = k(_result); _pending = _pending - 1; } return _result; }
      else { _pending = _pending + 1; <the next call's parameters>; }
    }
    v}

    The continuations run in the order the machine would run them, after the
    base case, each on the value the previous one made; where each adds a
    constant, {!Cpp_passes.Counted_sums} writes their sum.

    Where [k] returns [x] itself there is nothing to count: the calls are
    tail calls whose value is named first. *)

open Names
open Cpp_ir.Type
open Cpp_ir.Stmt
open Cpp_ir.Expr
open Analysis

let id_pending = Id.of_string "_pending"

(** The base cases a counted loop writes the unwinding of at most: each
    writes it again. *)
let max_bases = 2

(** The one continuation [k] every call of [check] in [body] that is not a
    tail call returns, as the variable [x] the call's value is bound to and
    [k(x)], and the number of base cases; [None] where some call is followed
    by anything else, or two calls by different continuations.

    Only the flow of [body] is read: its statements, and the branches of the
    last of a list.  A call anywhere else -- a statement after a branch
    holding a call, a call nested in a value -- is not this shape. *)
let continuation check ret_ty body =
  let calls_in_stmts ss = collect_stmts check ~in_visitor:false ss <> [] in
  let calls_in e = collect_expr check e <> [] in
  let found = ref None and bases = ref 0 and shaped = ref true in
  let same (x, k) (x', k') =
    let k' = subst_expr [(x', x)] k' in
    try k = k' with Invalid_argument _ -> false
  in
  let rec flow = function
    | [] -> ()
    | [Bind_variable (x, (Declare _ | Declare_deduced _), e); Return (Some k)]
      when Option.has_some (check e) && List.length (collect_expr check e) = 1 ->
      let reads_only_x = List.for_all (Id.equal x) (free_vars_expr k) in
      let typed = match Cpp_ir.Typed.head e with Any_cast _ -> false | _ -> true in
      if calls_in k || (not reads_only_x) || not typed then shaped := false
      else (
        match !found with
        | None -> found := Some (x, k)
        | Some c -> if not (same c (x, k)) then shaped := false )
    | [Return (Some e)] when Option.has_some (check e) && List.length (collect_expr check e) = 1 -> ()
    | [Return (Some e)] -> if calls_in e then shaped := false else incr bases
    | [If {condition; then_; else_}] ->
      if calls_in condition then shaped := false;
      flow then_;
      flow else_
    | [Block ss] -> flow ss
    | [Match (scrut, branches, default)] ->
      if calls_in scrut.expr || List.exists (fun (b : branch) -> List.exists calls_in b.extra_conditions) branches
      then shaped := false;
      List.iter (fun (b : branch) -> flow b.body) branches;
      Option.iter flow default
    | [Custom_match m] ->
      if calls_in m.scrutinee then shaped := false;
      List.iter (fun (b : custom_branch) -> flow b.body) m.branches
    | [s] -> if calls_in_stmts [s] then shaped := false
    | s :: rest ->
      if calls_in_stmts [s] then shaped := false;
      flow rest
  in
  if (match ret_ty with Void | Reference _ | Const _ | Auto -> true | _ -> false) then None
  else begin
    flow body;
    match !found with
    | Some c when !shaped && !bases >= 1 && !bases <= max_bases -> Some c
    | Some _ | None -> None
  end

(** Whether the continuation [k] of [x] is [x] itself. *)
let is_identity (x, k) =
  match Cpp_ir.Typed.head k with
  | Local y | Move (Local y) -> Id.equal x y
  | _ -> false

(** [body] with each call that is not a tail call made a tail call counted
    pending, and each base case unwinding the pending continuations [k] of
    [x] on its value. *)
let counted check ret_ty ((x, k) as continuation) body =
  let identity = is_identity continuation in
  let result = id_result in
  let pending_plus n = Binary ((if n > 0 then Add else Subtract), Local id_pending, Literal (Int 1)) in
  let resumed = subst_expr [(x, result)] k in
  let unwind b =
    [ Cpp_ir.Typed.bind result ret_ty b;
      While
        ( Binary (Not_equal, Local id_pending, Literal (Int 0)),
          [Bind_variable (result, Existing, resumed); Bind_variable (id_pending, Existing, pending_plus (-1))] );
      Return (Some (Local result)) ]
  in
  let rec flow = function
    | [] -> []
    | [Bind_variable (_, (Declare _ | Declare_deduced _), e); Return (Some _)] when Option.has_some (check e) ->
      if identity then [Return (Some e)]
      else [Bind_variable (id_pending, Existing, pending_plus 1); Return (Some e)]
    | [Return (Some e)] when Option.has_some (check e) -> [Return (Some e)]
    | [Return (Some b)] -> if identity then [Return (Some b)] else unwind b
    | [If i] -> [If {i with then_ = flow i.then_; else_ = flow i.else_}]
    | [Block ss] -> [Block (flow ss)]
    | [Match (scrut, branches, default)] ->
      [Match (scrut, List.map (fun (b : branch) -> {b with body = flow b.body}) branches, Option.map flow default)]
    | [Custom_match m] ->
      [Custom_match {m with branches = List.map (fun (b : custom_branch) -> {b with body = flow b.body}) m.branches}]
    | s :: rest -> s :: flow rest
  in
  flow body

(** The counted loop of [body] ({!Tail.transform_tail} of {!counted}), or
    [None] where [body] is not of the shape ({!continuation}).  [tail] makes
    the tail loop of a body. *)
let loop ~tail check ret_ty body =
  Option.map
    (fun c ->
      let body = tail (counted check ret_ty c body) in
      if is_identity c then body
      else Cpp_ir.Typed.bind id_pending (External (Cpp_ir.Integer_type.spelling Size, [])) (Literal (Int 0)) :: body )
    (continuation check ret_ty body)
