(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A lambda invoked where a statement stands, written as its statements.
    See [invoked_lambdas.mli]. *)

open Names
module V = Cpp_ir.Variables
module Map = Cpp_ir.Map

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type ty = Cpp_ir.Lowered.Type.t
type lambda = Cpp_ir.Lowered.phase Cpp_ir.Grammar.Lambda.t

(* What the [return]s of the statements at hand give a value to. *)
type enclosing =
  | Returns of ty  (** a function, or a lambda, of a stated result type *)
  | Deduced  (** a lambda whose result type is what it returns *)

let invoked : expr -> lambda option = function
  | Call (_, Lambda ({params = []; type_params = []; capture = Runs_in_place; moved = []; fixpoint = None; _} as l), []) -> Some l
  | _ -> None

(* The statements [ss] and those nested in them, a lambda's aside. *)
let exists_stmt p ss =
  let exception Found in
  let rec visitor : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr = ignore; stmt; type_ = ignore}
  and stmt (s : stmt) =
    if p s then raise_notrace Found;
    Cpp_ir.Children.stmt visitor s
  in
  match List.iter stmt ss with () -> false | exception Found -> true

let has_return = exists_stmt (function Return _ -> true | _ -> false)
let returns_value = exists_stmt (function Return (Some _) -> true | _ -> false)
let declares_type = exists_stmt (function Local_struct _ | Local_type_alias _ -> true | _ -> false)

let set = Id.Set.of_list

(* The variables a statement binds for its own branches or body. *)
let headed (s : stmt) =
  match s with
  | Match (_, branches, _) ->
    List.concat_map
      (fun (b : _ Cpp_ir.Stmt.Match.branch) ->
        Option.List.cons b.var (List.map (fun (f : _ Cpp_ir.Stmt.Match.field_binding) -> f.name) b.field_bindings) )
      branches
  | Custom_match m ->
    List.concat_map
      (fun (b : _ Cpp_ir.Stmt.Custom_match.branch) -> List.map (fun (p : _ Cpp_ir.Stmt.Custom_match.param) -> p.name) b.params)
      m.branches
  | If_declaration {name; _} | While_declaration {name; _} | For_range (name, _, _) -> [name]
  | _ -> []

(* The variables a statement declares in the block it stands in: a match of
   one constructor is written without braces, its fields and its branch's
   statements in the block. *)
let rec declared (s : stmt) =
  match s with
  | Bind_variable (x, Declare_static _, _) -> [x]
  | Match (_, [b], None) -> headed s @ List.concat_map declared b.body
  | Custom_match {branches = [b]; _} -> headed s @ List.concat_map declared b.body
  | s -> V.declared_here s

(* [if (condition) then_ else else_], an empty [then_] written as the
   negated test of [else_]. *)
let choice condition then_ else_ : stmt list =
  match (then_, else_) with
  | [], [] -> if V.pure condition then [] else [Expression condition]
  | [], _ ->
    let condition = match Branch_tails.negation condition with Some c -> c | None -> Unary (Not, condition) in
    [If {condition; then_ = else_; else_ = []}]
  | _ -> [If {condition; then_; else_}]

exception Stays

(* [ss], a lambda's body, with [k e] for each [return e;]: every one must be
   the last thing its path does.  What follows an [if] one of whose branches
   returns is the other branch's.  [value] says whether every path must
   return one. *)
let rec tailed ~value (k : expr option -> stmt list) (ss : stmt list) : stmt list =
  let tailed = tailed ~value k in
  match ss with
  | [] -> if value then raise_notrace Stays else []
  | [Return (Some (Abort (msg, _)))] -> [Throw msg]
  | [Return e] -> k e
  | [(Throw _ | Throw_value _)] -> ss
  | [Block b] -> [Block (tailed b)]
  | If i :: rest when has_return (i.then_ @ i.else_) -> (
    match (Loop_shape.ends i.then_, Loop_shape.ends i.else_) with
    | true, _ -> choice i.condition (tailed i.then_) (tailed (i.else_ @ rest))
    | _, true -> choice i.condition (tailed (i.then_ @ rest)) (tailed i.else_)
    | false, false ->
      if rest = [] then choice i.condition (tailed i.then_) (tailed i.else_) else raise_notrace Stays )
  | [Match (scrut, branches, default)] when value || has_return ss ->
    [ Match
        ( scrut,
          List.map (fun (b : _ Cpp_ir.Stmt.Match.branch) -> {b with body = tailed b.body}) branches,
          Option.map tailed default ) ]
  | [Custom_match m] when value || has_return ss ->
    [ Custom_match
        {m with branches = List.map (fun (b : _ Cpp_ir.Stmt.Custom_match.branch) -> {b with body = tailed b.body}) m.branches} ]
  | [Switch s] when value || has_return ss ->
    [Switch {s with branches = List.map (fun (c, b) -> (c, tailed b)) s.branches; default = Option.map tailed s.default}]
  | s :: rest -> if has_return [s] then raise_notrace Stays else s :: tailed rest

(* A body whose one [return] is its last statement. *)
let straight ss =
  match List.rev ss with
  | (Return (Some e) : stmt) :: before when (match e with Abort _ -> false | _ -> true) && not (has_return before) ->
    Some (List.rev before, e)
  | _ -> None

(* As {!straight}, of a body that ends taking apart a value of one
   constructor, the only way through it: [f before e] is what stands for the
   [return] and all that comes after it, which the fields taken stay in
   scope of. *)
let rec single_path ss (f : stmt list -> expr -> stmt list) : stmt list option =
  match straight ss with
  | Some (before, e) -> Some (before @ f before e)
  | None -> (
    match List.rev ss with
    | (Match (scrut, [b], None) : stmt) :: before when not (has_return before) ->
      Option.map
        (fun body -> List.rev before @ [(Match (scrut, [{b with body}], None) : stmt)])
        (single_path b.body f)
    | Custom_match ({branches = [b]; _} as m) :: before when not (has_return before) ->
      Option.map
        (fun body -> List.rev before @ [(Custom_match {m with branches = [{b with body}]} : stmt)])
        (single_path b.body f)
    | _ -> None )

(* The type a body's own variable [y] is declared at, a value's. *)
let local_value ss y =
  List.find_map
    (fun (s : stmt) ->
      match s with
      | (Bind_variable (x, Declare (t, _), _) | Declare (x, t, _) | Declare_value_initialized (x, t)) when Id.equal x y -> (
        match t with Reference _ | Const _ | Auto -> None | t -> Some t )
      | _ -> None )
    ss

(* [e], a value a body returned, given to something else: a variable of the
   body's own is not read again. *)
let given body (e : expr) : expr =
  match e with Local y when Option.has_some (local_value body y) -> Move e | _ -> e

(* [x = e;], nothing where [e] is [x]. *)
let assigned x (e : expr) : stmt list =
  match e with (Local y | Move (Local y)) when Id.equal x y -> [] | _ -> [Bind_variable (x, Existing, e)]

(* What is left of a value [e] nothing reads. *)
let discarded : expr option -> stmt list = function Some e when not (V.pure e) -> [Expression e] | _ -> []

(* Whether [T x;] can be declared before it has a value. *)
let assignable : ty -> bool = function
  | Auto | Decltype_auto | Reference _ | Const _ | Void -> false
  | _ -> true

(* [e] with the invoked lambda it evaluates first, if any, and what [e] is
   given the lambda's value.  Operands C++ evaluates in no stated order may
   run in this one. *)
let rec first (e : expr) : (lambda * (expr -> expr)) option =
  match invoked e with
  | Some l -> Some (l, Fun.id)
  | None ->
    let inside e' (rebuild : expr -> expr) = Option.map (fun (l, k) -> (l, fun v -> rebuild (k v))) (first e') in
    ( match e with
    | Binary (o, a, b) when o <> Assign -> inside a (fun a -> Binary (o, a, b))
    | Unary (((Not | Negate | Bit_not) as o), a) -> inside a (fun a -> Unary (o, a))
    | Mapped_operation (r, a) -> inside a (fun a -> Mapped_operation (r, a))
    | Integer_conversion (k, t, a) -> inside a (fun a -> Integer_conversion (k, t, a))
    | Access_call (o, a, m, args) -> inside a (fun a -> Access_call (o, a, m, args))
    | _ -> None )

let transform_decl (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
  let globals = Shared_args.bare_globals d in
  let used = ref globals in
  let note ss = used := Id.Set.union !used (set (V.declared ss @ V.free_in_body ss)) in
  let fresh x =
    let x = Base.Common.rename_id x !used in
    used := Id.Set.add x !used;
    x
  in
  (* [body] with each variable it declares in its block that [taken] holds,
     and each it declares anywhere that is [target], under a fresh name. *)
  let apart ?target taken body =
    let clashing =
      List.filter (fun x -> Id.Set.mem x taken) (List.concat_map declared body)
      @ match target with Some x when V.mem x (V.declared body) -> [x] | _ -> []
    in
    let clashing = Id.Set.elements (set clashing) in
    let read = set (V.free_in_body body) in
    if List.exists (fun x -> Id.Set.mem x read) clashing then raise_notrace Stays;
    match List.map (fun x -> (x, fresh x)) clashing with
    | [] -> body
    | renamed -> Local_closures.rename_ids (fun x -> match List.assoc_opt x renamed with Some y -> y | None -> x) body
  in
  let tries f = try Some (f ()) with Stays -> None in
  (* The statements [s] and the [rest] after it are, or [None]; [scope] the variables declared where it
     stands, [after] those the statements after it declare or read. *)
  let opened enclosing scope after (s : stmt) (rest : stmt list) : stmt list option =
    let ahead = Option.map (fun ss -> ss @ rest) in
    let taken = lazy (Id.Set.union globals (Id.Set.union scope (Lazy.force after))) in
    let straightly l k =
      tries (fun () ->
          if declares_type l.Cpp_ir.Grammar.Lambda.body then raise_notrace Stays;
          let body = apart (Lazy.force taken) l.body in
          let stated e = l.return_type = None || Cpp_ir.Typed.carried e = Option.map (fun t -> Cpp_ir.Value_type.Typed t) l.return_type in
          match
            single_path body (fun before e -> if stated e then k (given before e) @ rest else raise_notrace Stays)
          with
          | Some ss -> ss
          | None -> raise_notrace Stays )
    in
    match s with
    | Return (Some e) -> (
      match invoked e with
      | Some l when
          (match (enclosing, l.return_type) with
          | Returns (Reference _ | Decltype_auto), _ -> false
          | Returns Void, _ -> not (returns_value l.body)
          | (Returns _ | Deduced), None -> true
          | Returns t, Some t' -> compare t t' = 0
          | Deduced, Some _ -> false)
          && (enclosing = Returns Void || Loop_shape.ends l.body || straight l.body <> None || returns_value l.body)
          && not (declares_type l.body) ->
        ahead (tries (fun () -> apart scope l.body))
      | Some _ -> None
      | None -> Option.bind (first e) (fun (l, k) -> straightly l (fun e -> [Return (Some (k e))])) )
    | Expression e when invoked e <> None ->
      let l = Option.get (invoked e) in
      ahead
      @@ tries (fun () ->
          if declares_type l.body then raise_notrace Stays;
          tailed ~value:false
            discarded
            (apart (Lazy.force taken) l.body) )
    | Bind_variable (x, b, e) when invoked e <> None -> (
      let l = Option.get (invoked e) in
      let stated : ty option =
        match (b, l.return_type) with
        | Declare (Auto, _), t | Declare_deduced (_, _), t -> t
        | Declare (t, _), _ | Declare_static t, _ -> Some t
        | Existing, _ -> None
      in
      let binder = match b with Declare (_, b) | Declare_deduced (_, b) -> b | Declare_static _ | Existing -> None in
      let declares = b <> Existing in
      match b with
      | Declare_static _ | Declare (Reference _, _) -> None
      | _ ->
        tries (fun () ->
            if declares_type l.body || (declares && V.mem x (V.free_in_body l.body)) then raise_notrace Stays;
            let taken = Id.Set.remove x (Lazy.force taken) in
            match (straight l.body, stated) with
            (* The variable the body returns is the one declared. *)
            | Some (before, Local y), _
              when declares
                   && (match (local_value before y, stated) with Some t, Some t' -> compare t t' = 0 | Some _, None -> true | None, _ -> false)
                   && (Id.equal x y || not (V.mem x (V.declared before))) ->
              let before = if Id.equal x y then before else Local_closures.rename_ids (fun z -> if Id.equal z y then x else z) before in
              apart (Id.Set.remove x taken) before @ rest
            | _, stated when declares && single_path l.body (fun _ _ -> []) <> None -> (
              let body = apart ~target:x (Id.Set.add x taken) l.body in
              let b : _ Cpp_ir.Grammar.Binding.t = match stated with Some t -> Declare (t, binder) | None -> b in
              match single_path body (fun before e -> Bind_variable (x, b, given before e) :: rest) with
              | Some ss -> ss
              | None -> raise_notrace Stays )
            (* A variable nothing reads is not declared to be assigned. *)
            | _ when declares && not (Id.Set.mem x (set (V.free_in_body rest)) || Id.Set.mem x (Lazy.force after)) ->
              tailed ~value:true discarded (apart taken l.body) @ rest
            | _, Some t when declares && assignable t ->
              let body = apart ~target:x (Id.Set.add x taken) l.body in
              (Declare (x, t, binder) : stmt)
              :: tailed ~value:true
                   (function Some e -> assigned x (given body e) | None -> raise_notrace Stays)
                   body
              @ rest
            | _ when not declares ->
              let body = apart ~target:x (Id.Set.add x taken) l.body in
              tailed ~value:true
                (function Some e -> assigned x (given body e) | None -> raise_notrace Stays)
                body
              @ rest
            | _ -> raise_notrace Stays ) )
    | Bind_variable (_, (Declare (Reference _, _) | Declare_static _), _) -> None
    | Bind_variable (x, b, e) -> Option.bind (first e) (fun (l, k) -> straightly l (fun e -> [Bind_variable (x, b, k e)]))
    | Structured_binding (u, xs, e) -> Option.bind (invoked e) (fun l -> straightly l (fun e -> [Structured_binding (u, xs, e)]))
    | If i -> Option.bind (first i.condition) (fun (l, k) -> straightly l (fun e -> [If {i with condition = k e}]))
    | _ -> None
  in
  (* The type a lambda deducing its result from its last [return] alone is
     given by a lambda invoked there that states one. *)
  let rec stated body =
    match List.rev body with
    | (Return (Some e) : stmt) :: before when not (has_return before) ->
      Option.bind (invoked e) (fun l -> match l.return_type with Some t -> Some t | None -> stated l.body)
    | _ -> None
  in
  let rec stmts enclosing scope (after : Id.Set.t Lazy.t) (ss : stmt list) : stmt list =
    match ss with
    | [] -> []
    | s :: rest -> (
      let after_s = lazy (Id.Set.union (Lazy.force after) (set (List.concat_map declared rest @ V.free_in_body rest))) in
      match opened enclosing scope after_s s rest with
      | Some ss -> stmts enclosing scope after ss
      | None ->
        let inner = Id.Set.union scope (set (headed s)) in
        let s = Map.stmt (rw enclosing inner after_s) s in
        s :: stmts enclosing (Id.Set.union scope (set (declared s))) after rest )
  and expr enclosing scope (e : expr) : expr =
    match e with
    | Lambda l ->
      let return_type = match l.return_type with None -> stated l.body | t -> t in
      let enclosing = match return_type with None | Some Auto -> Deduced | Some t -> Returns t in
      Map.expr (rw enclosing (Id.Set.union scope (set (List.filter_map snd l.params))) (lazy Id.Set.empty)) (Lambda {l with return_type})
    | e -> Map.expr (rw enclosing scope (lazy Id.Set.empty)) e
  and rw enclosing scope after =
    Map.make ~stmts:(stmts enclosing scope after) ~expr:(expr enclosing scope)
      ~stmt:(fun s -> match stmts enclosing scope after [s] with [s] -> s | ss -> Block ss)
      ~type_:Fun.id ()
  in
  let body (s : _ Cpp_ir.Decl.signature) ss =
    used := Id.Set.union globals (set (List.map fst s.params));
    note ss;
    let enclosing = match s.return_type with Auto -> Deduced | t -> Returns t in
    stmts enclosing (set (List.map fst s.params)) (lazy Id.Set.empty) ss
  in
  let d = Cpp_ir.Decl.map_bodies body d in
  (* What no body holds: the initialiser of a variable or member. *)
  let initialiser e =
    used := globals;
    note [Return (Some e)];
    expr Deduced Id.Set.empty e
  in
  Map.decl (Map.make ~stmts:Fun.id ~expr:initialiser ~stmt:Fun.id ~type_:Fun.id ()) d
