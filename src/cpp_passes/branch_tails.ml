(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What the branches of a conditional end with, written once.  See
    [branch_tails.mli]. *)

module V = Cpp_ir.Variables

type stmt = Cpp_ir.Lowered.Stmt.t

(* [f] applied to the body of every function and method [d] defines. *)
let on_bodies (f : stmt list -> stmt list) : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t =
  Cpp_ir.Decl.map_bodies (fun _ body -> f body)

(** {2 Trailing returns} *)

(* The one branch of an instantiated custom match whose body is the last
   code its template runs: a template with a single [%br] after which it
   writes nothing but closing braces and semicolons -- a pair taken apart,
   [auto [a, b] = p; %br0].  Control leaving that body leaves the match. *)
let tail_branch (m : _ Cpp_ir.Stmt.Custom_match.t) =
  match m.pieces with
  | Instantiated pieces -> (
    let closing = String.for_all (fun c -> String.contains " \t\n};" c) in
    let rec after_branch = function
      | Cpp_ir.Stmt.Custom_match.Branch i :: rest ->
        if List.for_all (function Cpp_ir.Stmt.Custom_match.Text t -> closing t | _ -> false) rest then Some i else None
      | _ :: rest -> after_branch rest
      | [] -> None
    in
    match List.filter (function Cpp_ir.Stmt.Custom_match.Branch _ -> true | _ -> false) pieces with
    | [_] -> after_branch pieces
    | _ -> None )
  | _ -> None

(* [ss], the tail of a function's body, without the [return;] control
   reaches its end with: its last statement if that is one, or the last
   statements of the branches of a conditional or a match that ends it, or
   of the tail branch of a custom match ({!tail_branch}).  A
   branch the drop would leave empty is an early exit, [return;] -- [if (c)
   {} else { ... }] reads worse than one -- except an [if]'s [else] branch,
   which is then not written.  An [if] left with neither branch is its
   condition, evaluated where it may have an effect. *)
let rec drop_tail fx (ss : stmt list) : stmt list =
  let keep_nonempty b = match drop_tail fx b with [] -> [(Return None : stmt)] | b' -> b' in
  match List.rev ss with
  | Return None :: rest -> List.rev rest
  | If i :: rest -> (
    let else_ = drop_tail fx i.else_ in
    let then_ = if else_ = [] then drop_tail fx i.then_ else keep_nonempty i.then_ in
    match (then_, else_) with
    | [], [] when Effects.effect_free fx i.condition -> List.rev rest
    | [], [] -> List.rev ((Expression i.condition : stmt) :: rest)
    | _ -> List.rev ((If {i with then_; else_} : stmt) :: rest) )
  | Match (scrut, branches, default) :: rest ->
    let branch (b : _ Cpp_ir.Stmt.Match.branch) = {b with body = keep_nonempty b.body} in
    List.rev ((Match (scrut, List.map branch branches, Option.map keep_nonempty default) : stmt) :: rest)
  | Custom_match m :: rest -> (
    match tail_branch m with
    | Some k ->
      let branches = List.mapi (fun i (b : _ Cpp_ir.Stmt.Custom_match.branch) -> if i = k then {b with body = keep_nonempty b.body} else b) m.branches in
      List.rev ((Custom_match {m with branches} : stmt) :: rest)
    | None -> ss )
  | Block b :: rest -> List.rev ((Block (drop_tail fx b) : stmt) :: rest)
  | _ -> ss

let drop_trailing_returns d = on_bodies (drop_tail (Effects.of_decl d)) d

(** {2 Common suffixes} *)

(* Whether [s] may run after the [if] rather than at the end of each of its
   branches: an assignment (to an expression, or to a variable already
   declared) or an expression, which jumps nowhere and declares nothing. *)
let movable (s : stmt) =
  match s with
  | Assign _ | Expression _ | Bind_variable (_, Existing, _) -> true
  | _ -> false

(* Structural equality, refusing what cannot be compared. *)
let same (a : stmt) (b : stmt) = try a = b with Invalid_argument _ -> false

(* The longest common suffix of [xs] and [ys] made of movable statements,
   with what precedes it in each: [(xs', ys', suffix)]. *)
let split_suffix xs ys =
  let rec go rx ry acc =
    match (rx, ry) with
    | x :: rx', y :: ry' when movable x && same x y -> go rx' ry' (x :: acc)
    | _ -> (List.rev rx, List.rev ry, acc)
  in
  go (List.rev xs) (List.rev ys) []

(* The pieces of a mapped type's view test, its scrutinee the value [0]. *)
let test_pieces test : Cpp_ir.Foreign.piece list =
  List.map
    (function Cpp_ir.Foreign_template.Text t -> Cpp_ir.Foreign.Text t | _ -> Cpp_ir.Foreign.Value 0)
    (Cpp_ir.Foreign_template.match_template test)

(* The test written by [pieces], spaces aside, its scrutinee [%scrut]. *)
let test_text (pieces : Cpp_ir.Foreign.piece list) =
  String.concat ""
    (List.map
       (fun (p : Cpp_ir.Foreign.piece) ->
         match p with Text t -> String.concat "" (String.split_on_char ' ' t) | Value _ -> "%scrut" | _ -> "\000")
       pieces)

(* The other constructor's test, where [c] tests a value of a mapped type of
   two constructors for one of them: each view's test recognises its
   constructor. *)
let other_test (c : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t option =
  match c with
  | Foreign (use, ({custom = Names.GlobRef.IndRef ind as r; values = [_]; _} as fr)) when Base.Mapping_plan.is_type_head r -> (
    match (Base.Mapping_plan.find r).interface with
    | Algebraic ctors -> (
      let views =
        List.filter_map
          (fun (k : Base.Mapping_plan.constructor) ->
            if Names.Ind.CanOrd.equal (fst k.source) ind then Some k.view else None )
          ctors
      in
      match views with
      | [Some v1; Some v2] when String.trim v1.test <> "true" && String.trim v2.test <> "true" ->
        let t = test_text fr.pieces in
        let other =
          if t = test_text (test_pieces v1.test) then Some v2.test
          else if t = test_text (test_pieces v2.test) then Some v1.test
          else None
        in
        Option.map (fun test -> (Foreign (use, {fr with pieces = test_pieces test}) : Cpp_ir.Lowered.Expr.t)) other
      | _ -> None )
    | Abstract -> None )
  | _ -> None

(* The negation of the condition [c], where it can be written without
   parentheses the printer might not supply: a comparison for equality
   flipped, a negation dropped, a variable negated, one constructor's test
   of a mapped type of two constructors the other's ({!other_test}).  Any
   other mapping's text -- [a < b] -- is not negated: [!] would bind to its
   first operand. *)
let rec negation (c : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t option =
  match c with
  | Binary (Equal, a, b) -> Some (Binary (Not_equal, a, b))
  | Binary (Not_equal, a, b) -> Some (Binary (Equal, a, b))
  | Mapped_operation (r, c) -> Option.map (fun c -> (Mapped_operation (r, c) : Cpp_ir.Lowered.Expr.t)) (negation c)
  | Unary (Not, a) -> Some a
  | Local _ -> Some (Unary (Not, c))
  | c -> other_test c

(* An [if] whose branches share a suffix reading no variable either branch
   declares, followed by that suffix.  The suffix is cut down from its front
   until it reads none: what remains still ends both branches.  A [then]
   branch left empty takes the [else] branch under the negated condition;
   where the condition cannot be negated plainly ({!negation}), nothing is
   hoisted, since [if (c) {} else { ... }] reads worse than the repeated
   statements. *)
let hoist (s : stmt) : stmt list =
  match s with
  | If ({then_ = _ :: _; else_ = _ :: _; _} as i) ->
    let then_, else_, suffix = split_suffix i.then_ i.else_ in
    let rec fit then_ else_ suffix =
      match suffix with
      | [] -> [s]
      | s0 :: rest ->
        let declared = V.declared then_ @ V.declared else_ in
        if List.exists (fun x -> V.mem x declared) (V.free_in_body suffix) then
          fit (then_ @ [s0]) (else_ @ [s0]) rest
        else
          match (then_, else_) with
          | [], [] when V.pure i.condition -> suffix
          | [], [] -> (Expression i.condition : stmt) :: suffix
          | [], _ -> (
            match negation i.condition with
            | Some condition -> (If {condition; then_ = else_; else_ = []} : stmt) :: suffix
            | None -> [s] )
          | _ -> (If {i with then_; else_} : stmt) :: suffix
    in
    fit then_ else_ suffix
  | _ -> [s]

let hoist_common_suffixes (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
  let rec stmts ss = List.concat_map (fun s -> hoist (stmt s)) ss
  and stmt s = Cpp_ir.Map.stmt (rw ()) s
  and expr e = Cpp_ir.Map.expr (rw ()) e
  and rw () = Cpp_ir.Map.make ~stmts ~expr ~stmt ~type_:Fun.id () in
  Cpp_ir.Map.decl (rw ()) d

(** {2 Exits} *)

(* Whether control never runs past the end of [ss]: it ends with a jump --
   [return], [throw], [continue], [break], an abort -- or with an [if] both
   of whose branches end so, or a block that does. *)
let rec exits (ss : stmt list) =
  match List.rev ss with
  | (Return _ | Throw _ | Throw_value _ | Continue | Break | Expression (Abort _)) :: _ -> true
  | If {then_; else_; _} :: _ -> exits then_ && exits else_
  | Block b :: _ -> exits b
  | _ -> false

type branch = Cpp_ir.Lowered.phase Cpp_ir.Stmt.Match.branch

(* Whether a match of [branches] on [scrut] may test its first branch alone,
   the others following in the enclosing block: a dispatch on a variant read
   through a local or the receiver, so that reading it twice reads it alike,
   by constructor alone. *)
let guard (scrut : _ Cpp_ir.Stmt.Match.scrutinee) (branches : branch list) =
  (not scrut.flat)
  && Option.has_some (Cpp_ir.Stmt.Match.variant scrut)
  && List.for_all (fun (b : branch) -> b.extra_conditions = []) branches

(* The names [b] declares in the block it is written in, written alone:
   its bindings and its body's declarations. *)
let branch_names (b : branch) =
  (match b.var with Some x -> [x] | None -> [])
  @ List.map (fun (f : _ Cpp_ir.Stmt.Match.field_binding) -> f.name) b.field_bindings
  @ List.concat_map V.declared_here b.body

(* Whether [b] reads what it binds. *)
let binds (b : branch) =
  let read = V.free_in_body b.body in
  match b.field_bindings with
  | [] -> ( match b.var with Some x -> V.mem x read | None -> false )
  | fields -> List.exists (fun (f : _ Cpp_ir.Stmt.Match.field_binding) -> V.mem f.name read) fields

let order_branches : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t =
  let first (a : branch) (b : branch) =
    match (exits a.body, exits b.body) with
    | true, false -> true
    | false, true -> false
    | _ -> binds b || not (binds a)
  in
  let rec stmt (s : stmt) : stmt =
    match Cpp_ir.Map.stmt (rw ()) s with
    | Match (scrut, [a; b], None)
      when (not scrut.flat) && List.for_all (fun (b : branch) -> b.extra_conditions = []) [a; b] && not (first a b) ->
      Match (scrut, [b; a], None)
    | s -> s
  and expr e = Cpp_ir.Map.expr (rw ()) e
  and rw () = Cpp_ir.Map.make ~expr ~stmt ~type_:Fun.id () in
  Cpp_ir.Map.decl (rw ())

(* [if (c) {} else { b }] is [if (!c) { b }], where the condition can be
   negated plainly ({!negation}) -- a mapping's text is not known to bind
   tighter than [!] -- and a match of two constructors the first of which does
   nothing tests the second alone. *)
let without_empty_branch (s : stmt) : stmt =
  match s with
  | If {condition; then_ = []; else_ = _ :: _ as then_} -> (
    match negation condition with Some condition -> If {condition; then_; else_ = []} | None -> s )
  | Match (scrut, [{body = []; extra_conditions = []; _}; ({body = _ :: _; extra_conditions = []; _} as b)], None)
    when not scrut.flat ->
    Match (scrut, [b], Some [])
  | s -> s

let flatten_exits : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t =
  Cpp_ir.Decl.map_bodies (fun (signature : _ Cpp_ir.Decl.signature) body ->
      (* How often each name is declared in the whole body, a parameter
         once: an [else] branch's names may join the enclosing block only
         where every declaration of them is in the branch. *)
      let count stmts =
        let counts = Hashtbl.create 16 in
        V.iter_declarations (fun x -> Hashtbl.replace counts x (1 + Option.default 0 (Hashtbl.find_opt counts x))) stmts;
        fun x -> Option.default 0 (Hashtbl.find_opt counts x)
      in
      let everywhere =
        let in_body = count body in
        fun x -> in_body x + if List.exists (fun (p, _) -> Names.Id.equal p x) signature.params then 1 else 0
      in
      (* The statements of an [else] branch may follow its [if] in the
         enclosing block where they declare nothing there; or where the [if]
         ends the block, so that no statement after it sees what they
         declare, and nothing else declares their names, so that none is
         declared twice in the block nor shadows a name the block refers
         to. *)
      let movable ~last (moved : stmt list) names =
        match names with
        | [] -> true
        | names ->
          last
          &&
          let here = count moved in
          List.for_all (fun x -> everywhere x = here x) names
      in
      let rec stmts (ss : stmt list) : stmt list =
        match ss with
        | [] -> []
        | s :: rest -> (
          match without_empty_branch (stmt s) with
          | If ({else_ = _ :: _ as else_; _} as i)
            when exits i.then_ && movable ~last:(rest = []) else_ (List.concat_map V.declared_here else_) ->
            (If {i with else_ = []} : stmt) :: (else_ @ stmts rest)
          | Match (scrut, [first; second], None)
            when exits first.body && guard scrut [first; second]
                 && movable ~last:(rest = []) [Match (scrut, [second], None)] (branch_names second) ->
            Match (scrut, [first], Some []) :: Match (scrut, [second], None) :: stmts rest
          | s -> s :: stmts rest )
      and stmt s = Cpp_ir.Map.stmt (rw ()) s
      and expr e = Cpp_ir.Map.expr (rw ()) e
      and rw () = Cpp_ir.Map.make ~stmts ~expr ~stmt ~type_:Fun.id () in
      stmts body )

(** {2 Returned choices} *)

type expr = Cpp_ir.Lowered.Expr.t

(* The type a returned value is a prvalue of, where it is stated: a call's
   result, a mapping's text's. *)
let rec returned_type (e : expr) : Cpp_ir.Lowered.Type.t option =
  match e with
  | Call ({yields = Typed t; _}, _, _) | Foreign (_, {yields = Some t; _}) -> Some t
  | Mapped_operation (_, e) -> returned_type e
  | _ -> None

(* How many expressions [e] holds; a lambda or a statement counts past any
   bound. *)
let size (e : expr) =
  let n = ref 0 in
  let rec visitor : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor =
    {expr = (fun e -> expr e); stmt = (fun _ -> n := !n + 1000); type_ = ignore}
  and expr (e : expr) =
    incr n;
    match e with Lambda _ -> n := !n + 1000 | e -> Cpp_ir.Children.expr visitor e
  in
  expr e;
  !n

(* At most this many expressions a branch's value may hold. *)
let choice_size = 12

(* The value a branch returns, its binding of a mapped type's field -- [const
   A &x = *o;], a read of the scrutinee its test held of -- read once and
   put where it is read. *)
let branch_value (ss : stmt list) : expr option =
  match (ss : stmt list) with
  | [Return (Some e)] -> Some e
  | [Bind_variable (x, Declare (Reference (Lvalue, Const _), _), (Foreign (_, {custom = Names.GlobRef.IndRef _ as r; _}) as init)); Return (Some e)]
    when Base.Mapping_plan.is_type_head r ->
    Local_facts.rewrite_read ~beside:(fun _ -> true) ~at:(function Local y when Names.Id.equal x y -> Some init | _ -> None) x e
  | _ -> None

(* Whether [c], a condition, is a value C++ converts to [bool] where a
   [bool] is returned: a comparison or a connective, a [bool] already, or a
   mapped type's test of its constructor, which converts as the condition it
   was written as. *)
let converts_to_bool (c : expr) =
  Simplify.is_bool c
  ||
  match c with
  | Foreign (_, {custom = Names.GlobRef.IndRef _ as r; values = [_]; _}) -> Base.Mapping_plan.is_type_head r
  | _ -> false

(* The C++ [bool] literal [e] is, a mapping's constant included. *)
let bool_literal (e : expr) : bool option =
  match e with
  | Literal (Bool b) -> Some b
  | Foreign (Constant, {pieces = [Text t]; values = []; _}) -> (
    match String.trim t with "true" -> Some true | "false" -> Some false | _ -> None )
  | _ -> None

(* [return c ? a : b;] for [if (c) return a; return b;]: two prvalues of
   one stated type, each small and neither possibly a proxy
   ({!Base.Table.may_be_proxy}); [return c;] or its negation where they are [true]
   and [false], and [c] a [bool] or, where the return type is [stated],
   converted to one. *)
let choice ~stated c (a : expr) (b : expr) : stmt option =
  let condition c = Simplify.is_bool c || (stated && converts_to_bool c) in
  match (bool_literal a, bool_literal b) with
  | Some true, Some false when condition c -> Some (Return (Some c))
  | Some false, Some true when condition c -> Option.map (fun c -> (Return (Some c) : stmt)) (negation c)
  | _ -> (
    match (returned_type a, returned_type b) with
    | Some t, Some t'
      when t = t' && size a <= choice_size && size b <= choice_size && not (Base.Table.may_be_proxy a || Base.Table.may_be_proxy b) ->
      Some (Return (Some (Conditional (c, a, b))))
    | _ -> None )

(* A function's return type is stated; a lambda's where it declares one. *)
let choose_returns : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t =
  let rec stmts ~stated (ss : stmt list) : stmt list =
    let ss = List.map (stmt ~stated) ss in
    let chosen c then_ else_ =
      match (branch_value then_, branch_value else_) with Some a, Some b -> choice ~stated c a b | _ -> None
    in
    match (List.rev ss : stmt list) with
    | (Return (Some _) as r) :: If {condition; then_; else_ = []} :: rev_rest -> (
      match chosen condition then_ [r] with Some s -> List.rev (s :: rev_rest) | None -> ss )
    | If {condition; then_; else_} :: rev_rest -> (
      match chosen condition then_ else_ with Some s -> List.rev (s :: rev_rest) | None -> ss )
    | _ -> ss
  and stmt ~stated s = Cpp_ir.Map.stmt (rw ~stated) s
  and expr ~stated (e : expr) : expr =
    match e with
    | Lambda l -> Lambda (Cpp_ir.Map.lambda (rw ~stated:(l.return_type <> None)) l)
    | e -> Cpp_ir.Map.expr (rw ~stated) e
  and rw ~stated = Cpp_ir.Map.make ~stmts:(stmts ~stated) ~expr:(expr ~stated) ~stmt:(stmt ~stated) ~type_:Fun.id () in
  Cpp_ir.Map.decl (rw ~stated:true)
