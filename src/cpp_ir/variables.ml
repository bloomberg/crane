(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The local variables code refers to, binds and assigns. *)

open Names
open Grammar

(** Whether [x] is among [xs]. *)
let mem x xs = List.exists (Id.equal x) xs

(** [xs] without the variables in [bound]. *)
let without bound xs = List.filter (fun x -> not (mem x bound)) xs

(** The variables a statement declares for the statements after it in its
    list. *)
let declared_here : type p. p Stmt.t -> Id.t list = function
  | Bind_variable (x, (Declare _ | Declare_deduced _), _) | Declare (x, _, _) | Declare_value_initialized (x, _) -> [x]
  | Foreign_block b -> [b.result]
  | Structured_binding (_, xs, _) -> xs
  | _ -> []

(* [bound] with [xs] added. *)
let binding xs bound = List.fold_left (fun b x -> Id.Set.add x b) bound xs

(* The one walk every question about the variables code refers to is
   answered from.  [note ~under_lambda ~write x] is called on each variable
   the walked code refers to that [bound] does not hold, in evaluation order
   -- a call's arguments first to last, an assignment's target before its
   value -- and repeated as often as it is met: [write] for a variable
   assigned, which is not a read of it, except through [=] written as an
   operator, whose target is read as well; [under_lambda] whether the
   reference is inside the body of a lambda the code holds, which may run any
   number of times.  A [decltype] in a type is not read. *)
type note = under_lambda:bool -> write:bool -> Id.t -> unit

let rec refs_expr : type p. note -> bool -> Id.Set.t -> p Expr.t -> unit =
 fun note under bound e ->
  let expr : p Expr.t -> unit = refs_expr note under bound in
  match e with
  | Local x -> if not (Id.Set.mem x bound) then note ~under_lambda:under ~write:false x
  | Call (_, f, args) ->
    expr f;
    List.iter expr args
  | Access_call (_, e, _, args) ->
    expr e;
    List.iter expr args
  | Method_call m ->
    expr m.receiver;
    List.iter expr m.args
  | Projection p ->
    expr p.record;
    List.iter expr p.args
  | Move e | Dereference e | Forward (_, e) | Member (e, _) | Project (e, _, _) | Access (_, e, _) | Scope (e, _, _)
    ->
    expr e
  | Binary (o, a, b) ->
    expr a;
    write_to note under bound o a;
    expr b
  | Unary ((Increment | Decrement), a) ->
    expr a;
    write_to note under bound Assign a
  | Aggregate a -> List.iter expr a.values
  | Local_aggregate a -> List.iter expr a.values
  | Lambda l -> refs_body note true (binding (List.filter_map snd l.params) bound) l.body
  | Requires q -> List.iter (fun (e, _) -> expr e) q.constraints
  | _ -> Children.expr {expr; stmt = ignore; type_ = ignore} e

(* What a branch, a loop or a declaring [if] binds is bound in it. *)
and refs_stmt : type p. note -> bool -> Id.Set.t -> p Stmt.t -> unit =
 fun note under bound s ->
  let expr : p Expr.t -> unit = refs_expr note under bound
  and body : Id.Set.t -> p Stmt.t list -> unit = refs_body note under in
  match s with
  | Return (Some e) | Throw_value e | Expression e | Bind_variable (_, (Declare _ | Declare_deduced _ | Declare_static _), e)
  | Structured_binding (_, _, e) ->
    expr e
  | Bind_variable (x, Existing, e) ->
    write_to note under bound Assign (Local x);
    expr e
  | Assign (l, e) ->
    expr l;
    write_to note under bound Assign l;
    expr e
  | If i ->
    expr i.condition;
    body bound i.then_;
    body bound i.else_
  | If_constexpr i ->
    body bound i.then_;
    body bound i.else_
  | Custom_match m ->
    expr m.scrutinee;
    List.iter
      (fun (b : p Custom_match.branch) ->
        body (binding (List.map (fun (p : p Custom_match.param) -> p.name) b.params) bound) b.body )
      m.branches
  | Switch w ->
    expr w.scrutinee;
    List.iter (fun (_, b) -> body bound b) w.branches;
    Option.iter (body bound) w.default
  | Match (scrutinee, branches, default) ->
    expr scrutinee.expr;
    List.iter
      (fun (b : p Match.branch) ->
        let bound =
          binding (List.map (fun (f : p Match.field_binding) -> f.name) b.field_bindings) bound
          |> binding (match b.var with Some x -> [x] | None -> [])
        in
        List.iter (refs_expr note under bound) b.extra_conditions;
        body bound b.body )
      branches;
    Option.iter (body bound) default
  | Block ss -> body bound ss
  | If_declaration i ->
    expr i.init;
    body (Id.Set.add i.name bound) i.then_;
    body bound i.else_
  | For_range (x, e, b) ->
    expr e;
    body (Id.Set.add x bound) b
  | While_declaration w ->
    expr w.init;
    body (Id.Set.add w.name bound) w.body
  | While (c, b) ->
    expr c;
    body bound b
  | Foreign_block b -> List.iter expr b.values
  | Return None | Declare _ | Throw _ | Assert _ | Foreign_text _ | Comment _ | Local_struct _ | Local_type_alias _
  | Declare_value_initialized _ | Continue | Break ->
    ()

(* The variable [o] assigns, where [o] is an assignment to one. *)
and write_to : type p. note -> bool -> Id.Set.t -> Binary_operator.t -> p Expr.t -> unit =
 fun note under bound o target ->
  match (o, target) with
  | Assign, Local x when not (Id.Set.mem x bound) -> note ~under_lambda:under ~write:true x
  | _ -> ()

(* A variable a statement declares is bound in the statements after it. *)
and refs_body : type p. note -> bool -> Id.Set.t -> p Stmt.t list -> unit =
 fun note under bound stmts ->
  ignore
    (List.fold_left
       (fun bound (s : p Stmt.t) ->
         refs_stmt note under bound s;
         binding (declared_here s) bound )
       bound stmts )

(* The variables a walk notes, in order. *)
let collect walk x =
  let acc = ref [] in
  walk (fun ~under_lambda:_ ~write y -> if not write then acc := y :: !acc) false Id.Set.empty x;
  List.rev !acc

(** The variables an expression refers to without binding them, in the
    order they are met, repeated as often as they are met.  A call's
    arguments are met first to last; a [decltype] in a type is not read. *)
let free_in_expr e = collect refs_expr e

(** The variables a statement refers to without binding them: what a
    branch, a loop or a declaring [if] binds is not free in it.  A variable
    assigned is referred to. *)
let free_in_stmt s = collect refs_stmt s

(** The variables a statement list refers to without binding them, a
    variable a statement declares not free in the statements after it. *)
let free_in_body ss = collect refs_body ss

(** Whether [e] refers to [x] without binding it. *)
let mentions x e =
  let exception Found in
  try
    refs_expr
      (fun ~under_lambda:_ ~write y -> if (not write) && Id.equal x y then raise_notrace Found)
      false Id.Set.empty e;
    false
  with Found -> true

(** Whether some lambda [stmts] hold reads [x], which [stmts] do not bind:
    the lambda may run after anything that follows it. *)
let read_in_lambda x stmts =
  let exception Found in
  try
    refs_body
      (fun ~under_lambda ~write y -> if under_lambda && (not write) && Id.equal x y then raise_notrace Found)
      false Id.Set.empty stmts;
    false
  with Found -> true

(** How often code reads each variable it does not bind, counted to two,
    and which it assigns: what the passes that drop, inline or rename a
    binding ask.  A read in a lambda's body counts as two, as the lambda may
    run any number of times.

    A statement list's uses are built backward, one statement at a time
    ({!Uses.cons}): a pass walking a list from its end has the uses of what
    follows each statement at no further cost. *)
module Uses = struct
  (** The variables read once, those read more often (disjoint), and those
      assigned. *)
  type t = {
    once : Id.Set.t;
    many : Id.Set.t;
    written : Id.Set.t;
  }

  let empty = {once = Id.Set.empty; many = Id.Set.empty; written = Id.Set.empty}

  let read_many x u = {u with once = Id.Set.remove x u.once; many = Id.Set.add x u.many}

  let read x u =
    if Id.Set.mem x u.many || Id.Set.mem x u.once then read_many x u else {u with once = Id.Set.add x u.once}

  (** [reads u x] is how often [u] reads [x]: [0], [1], or [2] for any
      more. *)
  let reads u x = if Id.Set.mem x u.many then 2 else if Id.Set.mem x u.once then 1 else 0

  (** Whether [u] reads [x]. *)
  let is_read x u = Id.Set.mem x u.once || Id.Set.mem x u.many

  (** Whether [u] assigns [x]. *)
  let is_written x u = Id.Set.mem x u.written

  (** The variables [u] reads. *)
  let read_vars u = Id.Set.union u.once u.many

  let union a b =
    let many = Id.Set.union (Id.Set.union a.many b.many) (Id.Set.inter a.once b.once) in
    {once = Id.Set.diff (Id.Set.union a.once b.once) many; many; written = Id.Set.union a.written b.written}

  let without xs u =
    List.fold_left
      (fun u x -> {once = Id.Set.remove x u.once; many = Id.Set.remove x u.many; written = Id.Set.remove x u.written})
      u xs

  let counting walk x =
    let u = ref empty in
    walk
      (fun ~under_lambda ~write y ->
        u := if write then {!u with written = Id.Set.add y !u.written} else if under_lambda then read_many y !u else read y !u )
      false Id.Set.empty x;
    !u

  (** The uses of an expression. *)
  let of_expr e = counting refs_expr e

  (** The uses of a statement. *)
  let of_stmt s = counting refs_stmt s

  (** [cons s rest] is the uses of [s] followed by statements whose uses are
      [rest]: what [s] declares is another variable there. *)
  let cons s rest = union (of_stmt s) (without (declared_here s) rest)

  (** The uses of a statement list. *)
  let of_body ss = List.fold_right cons ss empty

  (** Each statement of a list with the uses of the statements after it,
      each built from the next only when asked. *)
  let suffixes ss =
    fst (List.fold_right (fun s (acc, after) -> ((s, after) :: acc, lazy (cons s (Lazy.force after)))) ss ([], lazy empty))
end

(** The variables [stmts] assign after declaring them, anywhere, a lambda's
    body included. *)
let assigned : type p. p Stmt.t list -> Id.Set.t =
 fun stmts ->
  let acc = ref Id.Set.empty in
  let rec visitor = {Children.expr = (fun e -> expr e); stmt = (fun s -> stmt s); type_ = (fun _ -> ())}
  and stmt (s : p Stmt.t) =
    ( match s with
    | Bind_variable (x, Existing, _) | Assign (Local x, _) | Expression (Binary (Assign, Local x, _)) ->
      acc := Id.Set.add x !acc
    | _ -> () );
    Children.stmt visitor s
  and expr (e : p Expr.t) =
    (match e with Binary (Assign, Local x, _) | Unary ((Increment | Decrement), Local x) -> acc := Id.Set.add x !acc | _ -> ());
    Children.expr visitor e
  in
  List.iter stmt stmts;
  !acc

(** The variables [stmts] move out of, anywhere: by [std::move], and into the
    captures of a lambda that takes them by move. *)
let moved : type p. p Stmt.t list -> Id.Set.t =
 fun stmts ->
  let acc = ref Id.Set.empty in
  let rec visitor = {Children.expr = (fun e -> expr e); stmt = (fun s -> Children.stmt visitor s); type_ = (fun _ -> ())}
  and expr (e : p Expr.t) =
    ( match e with
    | Move (Local x) -> acc := Id.Set.add x !acc
    | Lambda l -> acc := binding l.moved !acc
    | _ -> () );
    Children.expr visitor e
  in
  List.iter (Children.stmt visitor) stmts;
  !acc

(** [f x] for each variable [stmts] declare at any depth, a lambda's
    parameters included, as often as they declare it, in order. *)
let iter_declarations : type p. (Id.t -> unit) -> p Stmt.t list -> unit =
 fun note stmts ->
  let rec visitor = {Children.expr = (fun e -> expr e); stmt = (fun s -> stmt s); type_ = (fun _ -> ())}
  and stmt (s : p Stmt.t) =
    ( match s with
    | Bind_variable (x, (Declare _ | Declare_deduced _), _)
    | Declare (x, _, _)
    | Declare_value_initialized (x, _)
    | If_declaration {name = x; _}
    | While_declaration {name = x; _}
    | For_range (x, _, _) ->
      note x
    | Structured_binding (_, xs, _) -> List.iter note xs
    | Foreign_block b -> note b.result
    | Match (_, branches, _) ->
      List.iter
        (fun (b : p Match.branch) ->
          Option.iter note b.var;
          List.iter (fun (f : p Match.field_binding) -> note f.name) b.field_bindings )
        branches
    | Custom_match m ->
      List.iter
        (fun (b : p Custom_match.branch) -> List.iter (fun (p : p Custom_match.param) -> note p.name) b.params)
        m.branches
    | _ -> () );
    Children.stmt visitor s
  and expr (e : p Expr.t) =
    (match e with Lambda l -> List.iter (fun (_, x) -> Option.iter note x) l.params | _ -> ());
    Children.expr visitor e
  in
  List.iter stmt stmts

(** The variables [stmts] declare at any depth, each once, in the order they
    are first declared: the names a body would carry into any scope it is
    spliced into. *)
let declared : type p. p Stmt.t list -> Id.t list =
 fun stmts ->
  let acc = ref [] in
  iter_declarations (fun x -> if not (mem x !acc) then acc := x :: !acc) stmts;
  List.rev !acc

(** Whether the mapped constructor [r] performs something rather than
    building a value: an event's ({!Base.Mapping_plan.is_event_constructor},
    which sets this). *)
let performs : (GlobRef.t -> bool) ref = ref (fun _ -> false)

(** Whether evaluating [e] has no effect: a variable, a literal, a
    constructor applied to pure arguments (built by its mapping's operators
    included), an aggregate of them, an operator other than assignment,
    address-of or a step on them. *)
let rec pure : type p. p Expr.t -> bool = function
  | Entity ((GlobRef.ConstructRef _ as r), _, _) | Call (_, Entity ((GlobRef.ConstructRef _ as r), _, _), _)
    when !performs r ->
    false
  | Local _ | Literal _ | Enum_value _ | Numeral _ | Entity (GlobRef.ConstructRef _, _, _) -> true
  | Aggregate a -> List.for_all pure a.values
  | Local_aggregate a -> List.for_all pure a.values
  | Braced es | List_literal (_, _, _, es) -> List.for_all pure es
  | Call (_, Entity (GlobRef.ConstructRef _, _, _), args) -> List.for_all pure args
  | Mapped_operation (GlobRef.ConstructRef _, e) -> pure e
  | Binary (o, a, b) -> o <> Assign && pure a && pure b
  | Unary ((Not | Negate | Bit_not), a) -> pure a
  | Integer_conversion (_, _, a) -> pure a
  | _ -> false

(** Whether [e] evaluates each of its operands whenever it is evaluated: not
    a lambda, a conditional or a connective. *)
let evaluates_operands : type p. p Expr.t -> bool = function
  | Lambda _ | Conditional _ | Binary ((And | Or), _, _) -> false
  | _ -> true

(** [lambda_needs_capture params body] is [(needs_capture, uses_this)]:
    whether a lambda of these parameters and this body must capture, as it
    names a variable it neither binds nor declares (its own, or one a nested
    lambda names) or names the enclosing [this]; and whether it names
    [this]. *)
let lambda_needs_capture : type p. (p Type.t * Id.t option) list -> p Stmt.t list -> bool * bool =
 fun params body ->
  let names ps =
    List.fold_left (fun acc (_, x) -> match x with Some id -> Id.Set.add id acc | None -> acc) Id.Set.empty ps in
  let uses_this = ref false in
  let rec collect_from_expr (refs, decls) (e : p Expr.t) =
    match e with
    | Local id -> (Id.Set.add id refs, decls)
    | Dereference e -> collect_from_expr (refs, decls) e
    | This | Shared_from_this _ ->
      uses_this := true;
      (refs, decls)
    | Lambda {params = inner_params; body = inner_body; _} ->
      let inner_refs, inner_decls = List.fold_left collect_from_stmt (Id.Set.empty, Id.Set.empty) inner_body in
      let inner_free = Id.Set.diff inner_refs (Id.Set.union (names inner_params) inner_decls) in
      (Id.Set.union refs inner_free, decls)
    | _ ->
      let acc = ref (refs, decls) in
      Subterms.expr
        ~expr:(fun e' -> acc := collect_from_expr !acc e')
        ~stmts:(fun stmts -> acc := List.fold_left collect_from_stmt !acc stmts)
        e;
      !acc
  and collect_from_stmt (refs, decls) (s : p Stmt.t) =
    match s with
    | Declare (id, _, _) -> (refs, Id.Set.add id decls)
    | Bind_variable (id, binding, e) -> (
      let refs', decls' = collect_from_expr (refs, decls) e in
      match binding with
      | Declare _ | Declare_deduced _ | Declare_static _ -> (refs', Id.Set.add id decls')
      | Existing -> (Id.Set.add id refs', decls') )
    | Assign (lhs, e) ->
      let refs', decls' = collect_from_expr (refs, decls) lhs in
      collect_from_expr (refs', decls') e
    | Custom_match m ->
      List.fold_left
        (fun (r, d) (b : p Custom_match.branch) ->
          let branch_decls = List.fold_left (fun acc (q : p Custom_match.param) -> Id.Set.add q.name acc) d b.params in
          List.fold_left collect_from_stmt (r, branch_decls) b.body )
        (collect_from_expr (refs, decls) m.scrutinee)
        m.branches
    | Foreign_block b ->
      let refs', decls' = List.fold_left collect_from_expr (refs, decls) b.values in
      (refs', Id.Set.add b.result decls')
    | Match (scrut, branches, default) -> (
      let refs, decls = collect_from_expr (refs, decls) scrut.expr in
      let acc =
        List.fold_left
          (fun acc (br : p Match.branch) ->
            let refs', decls' = List.fold_left collect_from_expr acc br.extra_conditions in
            let branch_decls =
              let d =
                List.fold_left (fun d (fb : p Match.field_binding) -> Id.Set.add fb.name d) decls' br.field_bindings in
              match br.var with Some id -> Id.Set.add id d | None -> d
            in
            List.fold_left collect_from_stmt (refs', branch_decls) br.body )
          (refs, decls) branches
      in
      match default with Some stmts -> List.fold_left collect_from_stmt acc stmts | None -> acc )
    | _ ->
      let acc = ref (refs, decls) in
      Subterms.stmt
        ~expr:(fun e -> acc := collect_from_expr !acc e)
        ~stmts:(fun stmts -> acc := List.fold_left collect_from_stmt !acc stmts)
        s;
      !acc
  in
  let all_refs, local_decls = List.fold_left collect_from_stmt (Id.Set.empty, Id.Set.empty) body in
  let free_vars = Id.Set.diff all_refs (Id.Set.union (names params) local_decls) in
  ((not (Id.Set.is_empty free_vars)) || !uses_this, !uses_this)

(** Whether [e] is a lambda that captures nothing, or one such invoked at
    once with no argument: a value that names no variable of its scope, so
    the same wherever it is evaluated. *)
let closed_lambda : type p. p Expr.t -> bool =
 fun e ->
  let captureless (e : p Expr.t) =
    match e with Lambda {params; body; _} -> not (fst (lambda_needs_capture params body)) | _ -> false
  in
  match e with
  | Lambda _ -> captureless e
  | Call (_, f, []) -> captureless f
  | _ -> false
