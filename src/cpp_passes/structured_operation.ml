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
  && match (Base.Mapping_operation.find r).body with Structured _ -> true | Text _ -> false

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
  | Text _ -> (Base.Mapping_operation.splices op, None)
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

let lower_folded r body ~construction ~(instantiate : expr -> expr) ~(types : ty list)
    ~(yields : ty option) ~(values : expr list) : expr =
  let op = Base.Mapping_operation.find r in
  let values = Array.of_list values in
  let arg_type = argument_type op in
  let rec cpp_type : T.ty -> ty = function
    | Result -> (
      match yields with
      | Some t -> t
      | None -> CErrors.anomaly Pp.(str "a structured operation names ResultType at a use with no type: " ++ GlobRef.print r) )
    | Plan e -> Base.Mapping_plan.instantiate e types
  and string_literal (e : T.t) : expr option =
    match e with Arg i when i < Array.length values -> ( match values.(i) with Literal (String _) as v -> Some v | _ -> None ) | _ -> None
  and go (e : T.t) : expr =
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
      | v when List.exists (fun (a : Base.Mapping_operation.argument) -> a.position = i && Base.Mapping_operation.stored op a) op.arguments ->
        Deduced_literals.bare v
      | v -> v )
    | Lit (t, v) -> Literal (Integer (t, v))
    | Bool_lit b -> Literal (Bool b)
    (* No longer than a string can be: checked when the body was resolved. *)
    | String_lit s -> Literal (Characters (Option.get (Pstring.of_string s)))
    | Unop (o, a) -> Unary ((match o with Neg -> Negate | Not -> Not | Bit_not -> Bit_not), go a)
    (* A string literal beside a string object converts to it: [", " + s].
       Only two literals need one of them made the object. *)
    | Binop (o, a, b) -> (
      match (string_literal a, string_literal b) with
      | Some l, None -> ( match go b with Literal (Characters _) as b -> Binary (o, go a, b) | b -> Binary (o, l, b) )
      | None, Some l -> ( match go a with Literal (Characters _) as a -> Binary (o, a, go b) | a -> Binary (o, a, l) )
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
    | Convert (k, t, a) -> Integer_conversion (k, cpp_type t, go a)
    | Call (f, ts, args) -> Named_call (f, List.map cpp_type ts, List.map go args)
    (* A member read of a moved object moves the member, as
       {!Erasure.lower_access_moves}, which ran before, does. *)
    | Method (o, m, args) -> (
      match go o with
      | Move o -> Access_call (Dot, o, Id.of_string_soft m, List.map go args)
      | o -> Access_call (Dot, o, Id.of_string_soft m, List.map go args) )
    | Member (o, f) -> (
      match go o with
      | Move o -> Move (Access (Dot, o, Id.of_string_soft f))
      | o -> Access (Dot, o, Id.of_string_soft f) )
    | Index (o, i) -> ( match go o with Move o -> Index (o, go i) | o -> Index (o, go i) )
    | Build (t, args) -> Converting_construct (cpp_type t, List.map go args)
    | Enum_value (t, x) -> Type_member (cpp_type t, Id.of_string_soft x)
    | Verbatim s -> Foreign_text s
    | Construct_result _ -> go (construction ())
  in
  Mapped_operation (r, go body)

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
  | Text _ -> CErrors.anomaly Pp.(str "a text operation lowered as a structured one: " ++ GlobRef.print r)

let lower_local r ~plan ~types ~values =
  match Base.Mapping_operation.local_initialiser (Base.Mapping_operation.find r) plan with
  (* The value an argument is, as it is: no call of the operation is left
     to name, and the passes reading what an initialiser does see the
     argument itself. *)
  | Some (Arg i) -> List.nth_opt values i
  | Some t -> Some (lower_term r t ~instantiate:Fun.id ~types ~result:None ~yields:None ~values)
  | None -> None
