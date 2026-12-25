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

(** Capped concatenation retains the same prefix when reassociated.
    Accumulate the prefixes on descent, then append the base case. Only
    move literals and primitive character construction across a call. *)
let string_loop ~tail check ret_ty body =
  (* The byte cap used by the standard and BDE PrimString.cat mappings. *)
  let bound = 16777211 in
  let int n = Literal (Int n) in
  let integer n e =
    match Cpp_ir.Typed.head e with
    | Literal (Int k) -> k = n
    | Literal (Uint63 k) -> Uint63.equal k (Uint63.of_int n)
    | Literal (Integer (_, k)) -> Z.equal k (Z.of_int n)
    | _ -> false
  in
  let rec local x e =
    match Cpp_ir.Typed.head e with
    | Local y -> Id.equal x y
    | Move e -> local x e
    | _ -> false
  in
  let primitive name r =
    String.equal (Base.Table.kername_of_global r) ("Corelib.Strings.PrimString." ^ name)
  in
  let lower r values =
    if Base.Mapping_operation.is_operation_head r then begin
      let op = Base.Mapping_operation.find r in
      match (op.purity, op.body) with
      | Pure, Structured _ ->
        Some (Cpp_passes.Structured_operation.lower r ~instantiate:Fun.id ~types:[]
                ~result:(Some ret_ty) ~yields:(Some ret_ty) ~values)
      | _ -> None
    end else None
  in
  let native_string = function
    | External (("std::string" | "bsl::string"), []) -> true
    | _ -> false
  in
  let prefix x e =
    match Cpp_ir.Typed.head e with
    | Literal (String _ | Characters _) -> true
    | Call (_, Entity (r, [], _), [count; byte]) when primitive "make" r ->
      integer 1 count && Cpp_ir.Variables.pure byte
      && not (List.exists (Id.equal x) (free_vars_expr byte))
      && (match lower r [count; byte] with
          | Some (Mapped_operation (_, Converting_construct (t, [_; _]))) -> native_string t
          | _ -> false)
    | _ -> false
  in
  let cat x e =
    match Cpp_ir.Typed.head e with
    | Call (_, Entity (r, [], _), [a; b])
      when primitive "cat" r && local x b && prefix x a ->
      let lhs = Id.of_string "_prefix" in
      (match lower r [Local lhs; Local x] with
       | Some (Mapped_operation (_, Access_call (Dot, Binary (Add, a', b'), m, [zero; cap])))
         when Id.to_string m = "substr" && local lhs a' && local x b'
              && integer 0 zero && integer bound cap -> Some a
       | _ -> None)
    | _ -> None
  in
  let limit = Id.of_string "PRIM_STRING_MAX_LENGTH" in
  let accumulator = Id.of_string "_string_accumulator" in
  let result = Local accumulator in
  let method_ receiver name args = Access_call (Dot, receiver, Id.of_string name, args) in
  let append e =
    Expression (method_ result "append"
      [Converting_construct (ret_ty, [e]); int 0; Binary (Subtract, Local limit, method_ result "size" [])])
  in
  let calls ss = collect_stmts check ~in_visitor:false ss <> [] in
  let found = ref false in
  let rec flow = function
    | [] -> []
    | [Bind_variable (x, (Declare _ | Declare_deduced _), e); Return (Some k)]
      when Option.has_some (check e) && List.length (collect_expr check e) = 1 ->
      (match cat x k with
       | Some a -> found := true; [append a; Return (Some e)]
       | None -> raise Exit)
    | [Return (Some e)] when Option.has_some (check e) && List.length (collect_expr check e) = 1 ->
      [Return (Some e)]
    | [Return (Some e)] when not (calls [Return (Some e)]) ->
      [append e; Return (Some result)]
    | [If i] when collect_expr check i.condition = [] ->
      [If {i with then_ = flow i.then_; else_ = flow i.else_}]
    | [Block ss] -> [Block (flow ss)]
    | [Match (scrut, branches, default)]
      when collect_expr check scrut.expr = []
           && List.for_all (fun (b : branch) -> List.for_all (fun e -> collect_expr check e = []) b.extra_conditions) branches ->
      [Match (scrut, List.map (fun (b : branch) -> {b with body = flow b.body}) branches, Option.map flow default)]
    | [Custom_match m] when collect_expr check m.scrutinee = [] ->
      [Custom_match {m with branches = List.map (fun (b : custom_branch) -> {b with body = flow b.body}) m.branches}]
    | ((Bind_variable _ | Declare _) as s) :: rest when not (calls [s]) -> s :: flow rest
    | _ -> raise Exit
  in
  let supported =
    native_string ret_ty
    || match Cpp_passes.Structured_operation.plan_of_type ret_ty with
       | Some plan -> native_string (Base.Mapping_plan.cpp_type plan [])
       | None -> false
  in
  if supported then
    (try
       let body = flow body in
       if !found then
         let size = External (Cpp_ir.Integer_type.spelling Size, []) in
         Some
           (Cpp_ir.Typed.bind limit (Const size) (int bound)
           :: Cpp_ir.Typed.bind accumulator ret_ty (Braced [])
           :: tail body)
       else None
     with Exit -> None)
  else None

(** The counted loop of [body] ({!Tail.transform_tail} of {!counted}), or
    [None] where [body] is not of the shape ({!continuation}).  [tail] makes
    the tail loop of a body. *)
let loop ~tail check ret_ty body =
  match string_loop ~tail check ret_ty body with
  | Some _ as made -> made
  | None ->
    Option.map
      (fun c ->
        let body = tail (counted check ret_ty c body) in
        if is_identity c then body
        else Cpp_ir.Typed.bind id_pending (External (Cpp_ir.Integer_type.spelling Size, [])) (Literal (Int 0)) :: body )
      (continuation check ret_ty body)
