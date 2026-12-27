(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An operation mapping's structured body ({!Base.Mapping_term}) lowered at
    one use.  See [structured_operation.mli]. *)

open Names
module T = Base.Mapping_term

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t

(* The value of an integer literal a use supplies as an argument. *)
let literal_value (e : expr) : Z.t option =
  match e with
  | Numeral (_, n) -> Some n.value
  | Literal (Integer (_, v)) -> Some v
  | Literal (Int n) -> Some (Z.of_int n)
  | Literal (Uint63 x) -> Some (Z.of_string (Uint63.to_string x))
  | _ -> None

let structured r =
  Base.Table.is_mapped_operation r
  && match (Base.Mapping_operation.find r).body with Structured _ -> true | Statements _ | Text _ | Unsupported _ -> false

let rec mapped_type (t : ty) =
  match t with
  | Const t | In_namespace (_, t) -> mapped_type t
  | Entity_application (r, tys, _) when Base.Mapping_plan.is_type_head r -> Some (r, tys)
  | _ -> None

(* Through a type mapped to one of its type arguments ([itree E R] to
   [R]): the plan of that argument's type. *)
let rec plan_of_type t =
  match mapped_type t with
  | Some (g, tys) -> (
    let plan = Base.Mapping_plan.(at (find g) tys) in
    match (plan.transparent, plan.canonical) with
    | Some _, Parameter i -> Option.bind (List.nth_opt tys i) plan_of_type
    | _ -> Some plan )
  | None -> None

let argument_type (op : Base.Mapping_operation.t) i =
  Option.bind (List.nth_opt op.arguments i) (fun a -> a.integer)

let fold r op values =
  let values = Array.of_list values in
  let arg_literal i = if i < Array.length values then literal_value values.(i) else None in
  let fail d =
    CErrors.user_err Pp.(str "Crane: the operation mapping of" ++ spc () ++ Printer.pr_global r ++ str ":" ++ spc () ++ d)
  in
  T.fold ~fail ~arg_type:(argument_type op) ~arg_literal

type prepared = {callee : GlobRef.t; body : T.t}
type preparations = (int, prepared) Hashtbl.t

let create_preparations () = Hashtbl.create 8

(* The initial family is integer conditionals over read-only value operands.
   It does not require view conversion or in-place preparation. *)
let prepare_splices r ~(values : expr list) =
  let op = Base.Mapping_operation.find r in
  match op.body with
  | Text _ | Statements _ | Unsupported _ -> (Base.Mapping_operation.splices op, None)
  | Structured body ->
    let folded = fold r op values body in
    let prepared =
      match body with
      | Cond (Binop (Not_equal, Arg _, Lit _), Binop ((Divide | Modulo), Arg _, Arg _), (Arg _ | Lit _))
        when op.purity = Pure && op.result_view = None
                    && Base.Table.inline_custom_arity r = Some (List.length values)
                    && List.for_all
                         (fun (a : Base.Mapping_operation.argument) ->
                           (a.use = Read || a.use = Read_canonical) && a.view = None && Option.has_some a.integer)
                         op.arguments ->
        Some {callee = r; body = folded}
      | _ -> None
    in
    (T.splices folded, prepared)

let register preparations prepared : Cpp_ir.Lowered.phase Cpp_ir.Grammar.Call.preparation =
  let id = Hashtbl.length preparations in
  Hashtbl.add preparations id prepared;
  Prepared_operation id

let lookup preparations r (Cpp_ir.Grammar.Call.Prepared_operation id : Cpp_ir.Lowered.phase Cpp_ir.Grammar.Call.preparation) =
  match Hashtbl.find_opt preparations id with
  | Some p when GlobRef.CanOrd.equal r p.callee -> p
  | _ -> CErrors.anomaly Pp.(str "missing prepared structured operation: " ++ GlobRef.print r)

(* The type [t] names at a use of [r] at [types], yielding [yields]. *)
let cpp_type r ~(types : ty list) ~(yields : ty option) : T.ty -> ty = function
  | Result -> (
    match yields with
    | Some t -> t
    | None -> CErrors.anomaly Pp.(str "a structured operation names ResultType at a use with no type: " ++ GlobRef.print r) )
  | Plan e -> Base.Mapping_plan.instantiate e types

(* The term [body] of [r]'s mapping at one use, [local] the variable each
   local of the statements around it is.  An event is no operation: its
   arguments are of no known type, and stored nowhere. *)
let lower_folded r ?(local = fun x -> CErrors.anomaly Pp.(str "a structured operation names an unbound local: " ++ str x))
    (body : T.t) ~construction ~(instantiate : expr -> expr) ~(types : ty list)
    ~(yields : ty option) ~(values : expr list) : expr =
  let op = if Base.Mapping_operation.is_operation_head r then Some (Base.Mapping_operation.find r) else None in
  let values = Array.of_list values in
  let arg_type i = Option.bind op (fun op -> argument_type op i) in
  let stored i =
    match op with
    | Some op ->
      List.exists (fun (a : Base.Mapping_operation.argument) -> a.position = i && Base.Mapping_operation.stored op a) op.arguments
    | None -> false
  in
  let cpp_type = cpp_type r ~types ~yields in
  let string_literal (e : T.t) : expr option =
    match e with Arg i when i < Array.length values -> ( match values.(i) with Literal (String _) as v -> Some v | _ -> None ) | _ -> None
  in
  (* [e], lowered to [v], may be the string object a literal beside it
     converts to: it is of no integer type and no character array. *)
  let string_operand (e : T.t) (v : expr) =
    (not (Option.has_some (T.type_of ~arg_type e))) && match v with Literal (Characters _ | String _) -> false | _ -> true
  in
  (* The argument [i] where C++ takes an integer, of type [t] where one is
     stated: a number of no C++ integer type is read as its mapping says
     ([MachineInteger]), out of a value of the type and not an expression
     template of one; a literal is one of [t], or of a size. *)
  let machine_read ?(t = Cpp_ir.Integer_type.Size) i : expr option =
    let argument = Option.bind op (fun op -> List.nth_opt op.arguments i) in
    match Option.bind argument (fun (a : Base.Mapping_operation.argument) -> a.machine_integer) with
    | Some (g, text) when i < Array.length values -> (
      match literal_value values.(i) with
      | Some v when Cpp_ir.Integer_type.fits t v -> Some (Literal (Integer (t, v)))
      | _ ->
        let v = match values.(i) with Move v -> v | v -> v in
        let v : expr =
          if Base.Table.may_be_proxy v then Converting_construct (Base.Mapping_plan.(cpp_type (find g)) [], [v]) else v
        in
        let pieces =
          List.map
            (function
              | Cpp_ir.Foreign_template.Text s -> Cpp_ir.Foreign.Text s
              | Arg i -> Value i
              | _ -> CErrors.anomaly Pp.(str "a MachineInteger names a hole other than %value: " ++ GlobRef.print g))
            (Cpp_ir.Foreign_template.term_template text)
        in
        Some (Foreign (Call, {custom = g; types = []; values = [v]; yields = None; pieces})) )
    | _ -> None
  in
  let rec go (e : T.t) : expr =
    match e with
    | Arg i -> (
      if i >= Array.length values then
        CErrors.anomaly Pp.(str "a structured operation's argument is not supplied: " ++ GlobRef.print r);
      (* A Rocq string literal stands for the string object the body's
         operators and member accesses expect, not the character array it
         prints as. *)
      match values.(i) with
      | Literal (String s) as v -> Stdlib.Option.fold ~none:v ~some:instantiate (Deduced_literals.string_object s)
      (* A numeral stored as a component is converted to its type. *)
      | v when stored i -> Deduced_literals.bare v
      | v -> v )
    | Lit (t, v) -> Literal (Integer (t, v))
    | Bool_lit b -> Literal (Bool b)
    (* No longer than a string can be: checked when the body was resolved. *)
    | String_lit s -> Literal (Characters (Option.get (Pstring.of_string s)))
    | Unop (Neg, a) -> Unary (Negate, go a)
    | Unop (Not, a) -> Unary (Not, go a)
    | Unop (Bit_not, a) -> Unary (Bit_not, go a)
    | Unop (Deref, a) -> Dereference (go a)
    | Unop (Address_of, a) -> Unary (Address_of, go a)
    | Invoke (f, args) ->
      let f = go f in
      Cpp_ir.Build.call f (List.map go args)
    (* A string literal beside a string object converts to it: [", " + s].
       Beside anything else -- another literal, or a character [push]
       appends -- it is made the object. *)
    | Binop (o, a, b) -> (
      match (string_literal a, string_literal b) with
      | Some l, None -> ( match go b with b' when string_operand b b' -> Binary (o, l, b') | b' -> Binary (o, go a, b') )
      | None, Some l -> ( match go a with a' when string_operand a a' -> Binary (o, a', l) | a' -> Binary (o, a', go b) )
      | _ -> Binary (o, go a, go b) )
    (* At the operands' one type, where it is known: [crane::saturating_sub]
       deduces it from both operands, which a value of another integer type
       a mapping supplies for an argument -- a [std::size_t] length --
       would contradict.  Where both operands are evidently of it the
       argument goes ({!Contextual_spelling}). *)
    | Saturating (o, a, b) as e ->
      let at = match T.type_of ~arg_type e with Some t -> [(External (Cpp_ir.Integer_type.spelling t, []) : ty)] | None -> [] in
      Named_call (T.saturating_callee o, at, [go a; go b])
    | Cond (c, a, b) -> Conditional (go c, go a, go b)
    | Convert (k, (Plan (Int t) as target), Arg i) -> (
      match machine_read ~t i with
      | Some (Literal _ as v) -> v
      | Some v -> Integer_conversion (k, cpp_type target, v)
      | None -> Integer_conversion (k, cpp_type target, go (Arg i)) )
    | Convert (k, t, a) -> Integer_conversion (k, cpp_type t, go a)
    | Call (f, ts, args) -> Named_call (f, List.map cpp_type ts, List.map go args)
    (* A member read of a moved object moves the member, as
       {!Erasure.lower_access_moves}, which ran before, does. *)
    | Method (Unop (Deref, o), m, args) ->
      let o = go o in
      Access_call (Arrow, o, Id.of_string_soft m, List.map go args)
    | Member (Unop (Deref, o), f) -> Access (Arrow, go o, Id.of_string_soft f)
    | Method (o, m, args) -> (
      match go o with
      | Move o -> Access_call (Dot, o, Id.of_string_soft m, List.map go args)
      | o -> Access_call (Dot, o, Id.of_string_soft m, List.map go args) )
    | Member (o, f) -> (
      match go o with
      | Move o -> Move (Access (Dot, o, Id.of_string_soft f))
      | o -> Access (Dot, o, Id.of_string_soft f) )
    | Index (o, i) ->
      let index = match i with Arg n -> Stdlib.Option.value (machine_read n) ~default:(go i) | _ -> go i in
      ( match go o with Move o -> Index (o, index) | o -> Index (o, index) )
    | Build (t, args) -> Converting_construct (cpp_type t, List.map go args)
    | Enum_value (t, x) -> Type_member (cpp_type t, Id.of_string_soft x)
    | Verbatim s -> Foreign_text s
    | Local x -> Local (local x)
    | Construct_result _ -> go (construction ())
  in
  match body with
  | Local _ -> go body
  | _ -> Mapped_operation (r, go body)

let lower_term r body ~instantiate ~types ~result ~yields ~values =
  let op = Base.Mapping_operation.find r in
  let fold = fold r op values in
  let construction () =
    match Option.bind result plan_of_type with
    | Some plan -> fold (Base.Mapping_operation.construction op plan)
    | None -> CErrors.anomaly Pp.(str "a structured operation constructs a result that is not a mapped type: " ++ GlobRef.print r)
  in
  lower_folded r (fold body) ~construction ~instantiate ~types ~yields ~values

let lower_prepared {callee; body} ~instantiate ~types ~yields ~values =
  let construction () =
    CErrors.anomaly Pp.(str "a prepared integer conditional constructs a mapped type: " ++ GlobRef.print callee)
  in
  lower_folded callee body ~construction ~instantiate ~types ~yields ~values

let lower r ~instantiate ~types ~result ~yields ~values =
  match (Base.Mapping_operation.find r).body with
  | Structured t -> lower_term r t ~instantiate ~types ~result ~yields ~values
  | Statements _ | Text _ | Unsupported _ -> CErrors.anomaly Pp.(str "an operation lowered as a structured one: " ++ GlobRef.print r)

let lower_local r ~plan ~types ~values =
  match Base.Mapping_operation.local_initialiser (Base.Mapping_operation.find r) plan with
  (* The value an argument is, as it is: no call of the operation is left
     to name, and the passes reading what an initialiser does see the
     argument itself. *)
  | Some (Arg i) -> List.nth_opt values i
  | Some t -> Some (lower_term r t ~instantiate:Fun.id ~types ~result:None ~yields:None ~values)
  | None -> None

type destination =
  | Declared of Id.t * ty * Core.Binder.t option
  | Assigned of Id.t
  | Returned
  | Discarded

let lower_statements r (body : T.stmt list) ~fresh ~instantiate ~types ~yields ~values destination :
    Cpp_ir.Lowered.Stmt.t list option =
  let body =
    let fail d = CErrors.user_err Pp.(str "Crane: the mapping of" ++ spc () ++ Printer.pr_global r ++ str ":" ++ spc () ++ d) in
    if Base.Mapping_operation.is_operation_head r then
      let arguments = Array.of_list values in
      let arg_literal i = if i < Array.length arguments then literal_value arguments.(i) else None in
      T.fold_statements ~fail ~arg_type:(argument_type (Base.Mapping_operation.find r)) ~arg_literal body
    else body
  in
  let cpp_type = cpp_type r ~types ~yields in
  let falls_through = T.falls_through body in
  (* A result declared as the body declares the local it returns is that
     local. *)
  let result =
    match (destination, List.rev body) with
    | Declared (x, t, _), Return (Local y) :: before
      when List.exists (function T.Declare (y', t', _) | T.Init (y', t', _) -> String.equal y y' && compare (cpp_type t') t = 0 | _ -> false) before ->
      Some (y, x)
    | _ -> None
  in
  let names = Hashtbl.create 8 in
  let local x =
    match (result, Hashtbl.find_opt names x) with
    | Some (y, x'), _ when String.equal x y -> x'
    | _, Some x' -> x'
    | _, None ->
      let x' = fresh x in
      Hashtbl.add names x x';
      x'
  in
  let term e =
    let construction () =
      match Option.bind yields plan_of_type with
      | Some plan when Base.Mapping_operation.is_operation_head r ->
        Base.Mapping_operation.construction (Base.Mapping_operation.find r) plan
      | _ -> CErrors.anomaly Pp.(str "statements construct a result that is not a mapped type: " ++ GlobRef.print r)
    in
    lower_folded r ~local e ~construction ~instantiate ~types ~yields ~values
  in
  let binder x = match (result, destination) with Some (y, _), Declared (_, _, b) when String.equal x y -> b | _ -> None in
  let declare x (t : ty) args : Cpp_ir.Lowered.Stmt.t =
    match args with
    | [] -> Declare (local x, t, binder x)
    | _ ->
      let init : expr = Mapped_operation (r, Converting_construct (t, args)) in
      Bind_variable (local x, Declare (t, binder x), init)
  in
  (* Whether the one [Return] is the body's last statement, after which the
     result can be declared at its value. *)
  let straight = match List.rev body with Return _ :: _ -> true | _ -> false in
  (* A value given to a variable: a local is not read again. *)
  let given (e : expr) : expr = match e with Local _ -> Move e | _ -> e in
  let finish e : Cpp_ir.Lowered.Stmt.t list =
    match (destination, result) with
    | Returned, _ -> [Return (Some e)]
    | Declared _, Some _ -> []
    | Declared (x, t, b), None when straight -> [Bind_variable (x, Declare (t, b), given e)]
    | (Declared (x, _, _) | Assigned x), None -> [Bind_variable (x, Existing, given e)]
    | Assigned x, Some _ -> [Bind_variable (x, Existing, given e)]
    | Discarded, _ -> if Cpp_ir.Variables.pure e then [] else [Expression e]
  in
  let rec block ss = List.concat_map stmt ss
  (* The statements in braces of their own. *)
  and braced = function [T.Block b] -> block b | ss -> block ss
  and stmt (s : T.stmt) : Cpp_ir.Lowered.Stmt.t list =
    match s with
    | Declare (x, t, args) ->
      let args = List.map term args in
      [declare x (cpp_type t) args]
    | Bind (x, e) ->
      let e = term e in
      [Bind_variable (local x, Declare (Auto, None), e)]
    | Init (x, t, e) ->
      let e = term e in
      [Bind_variable (local x, Declare (cpp_type t, binder x), e)]
    | Assign (a, e) -> (
      match term a with
      | Local x -> [Bind_variable (x, Existing, term e)]
      | a -> [Assign (a, term e)] )
    | Do e -> [Expression (term e)]
    | If (c, a, b) ->
      let condition = term c in
      let then_ = braced a in
      [If {condition; then_; else_ = braced b}]
    | While (c, b) ->
      let c = term c in
      [While (c, braced b)]
    (* What a block that returns declares is destroyed where the function
       returns. *)
    | Block b when destination = Returned && not (T.falls_through b) -> block b
    | Block b -> [Block (block b)]
    | Throw (t, args) ->
      let args = List.map term args in
      [Throw_value (Mapped_operation (r, Converting_construct (cpp_type t, args)))]
    | Return e -> finish (term e)
  in
  match destination with
  (* A result no path gives has nothing to declare a variable at, and one
     given on several is assigned to a variable declared without a value,
     which a constant, a reference or a deduced type has none of. *)
  | (Declared _ | Assigned _) when not (T.returns body) -> None
  | Declared (_, (Auto | Decltype_auto | Reference _ | Const _), _) when not straight -> None
  | _ ->
    let declaration : Cpp_ir.Lowered.Stmt.t list =
      match destination with
      | Declared (x, t, b) when result = None && not straight -> [Declare (x, t, b)]
      | _ -> []
    in
    let body = declaration @ block body in
    Some (if destination = Returned && falls_through then body @ [Return None] else body)
