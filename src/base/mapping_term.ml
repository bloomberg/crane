(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** See [mapping_term.mli]. *)

open Mapping_descriptor
module It = Cpp_ir.Integer_type
module Op = Cpp_ir.Binary_operator

type ty = Result | Plan of Mapping_plan.type_expr
type saturating = Add_sat | Sub_sat | Mul_sat

type t =
  | Arg of int
  | Lit of It.t * Z.t
  | Bool_lit of bool
  | String_lit of string
  | Unop of Cpp.unop * t
  | Binop of Op.t * t * t
  | Saturating of saturating * t * t
  | Cond of t * t * t
  | Convert of Cpp.conversion * ty * t
  | Call of string * ty list * t list
  | Method of t * string * t list
  | Member of t * string
  | Index of t * t
  | Build of ty * t list
  | Enum_value of ty * string
  | Verbatim of string
  | Construct_result of t list

(* {1 Types} *)

let promote (t : It.t) : It.t = match t with I8 | I16 | U8 | U16 | Char | Uchar -> I32 | t -> t

(* The type of [a op b] for promoted [a], [b], where every platform agrees
   on it: [std::size_t] meets only itself, as it is [unsigned long] where
   [uint64_t] is [unsigned long long]. *)
let common (a : It.t) (b : It.t) : It.t option =
  if a = b then Some a
  else
    let rank : It.t -> int option = function I32 | U32 -> Some 1 | I64 | U64 -> Some 2 | _ -> None in
    match (rank a, rank b, It.signed a, It.signed b) with
    | Some ra, Some rb, Some sa, Some sb ->
      if sa = sb then Some (if ra >= rb then a else b)
      else
        let (u, ru), (s, rs) = if sa then ((b, rb), (a, ra)) else ((a, ra), (b, rb)) in
        if ru >= rs then Some u else Some s
    | _ -> None

let rec type_of ~(arg_type : int -> It.t option) (e : t) : It.t option =
  let ty = type_of ~arg_type in
  match e with
  | Arg i -> arg_type i
  | Lit (t, _) -> Some t
  | Unop ((Neg | Bit_not), e) -> Option.map promote (ty e)
  | Binop ((Add | Subtract | Multiply | Divide | Modulo | Bit_and | Bit_or | Bit_xor), a, b) -> (
    match (ty a, ty b) with Some a, Some b -> common (promote a) (promote b) | _ -> None )
  | Binop ((Shift_left | Shift_right), a, _) -> Option.map promote (ty a)
  (* [crane::saturating_add] and its kin take two operands of one type. *)
  | Saturating (_, a, b) -> ( match (ty a, ty b) with Some a, Some b when a = b -> Some a | _ -> None )
  | Cond (_, a, b) -> ( match (ty a, ty b) with Some a, Some b when a = b -> Some a | _ -> None )
  | Convert (_, Plan (Int t), _) -> Some t
  | _ -> None

(* {1 Resolution} *)

(* The operator [o] applies, its overflow behaviour aside. *)
let operator : Cpp.binop -> Op.t = function
  | Add _ -> Add
  | Sub _ -> Subtract
  | Mul _ -> Multiply
  | Div -> Divide
  | Mod -> Modulo
  | Less -> Less
  | Less_eq -> Less_equal
  | Greater -> Greater
  | Greater_eq -> Greater_equal
  | Equal -> Equal
  | Not_equal -> Not_equal
  | And -> And
  | Or -> Or
  | Bit_and -> Bit_and
  | Bit_or -> Bit_or
  | Bit_xor -> Bit_xor
  | Shl -> Shift_left
  | Shr -> Shift_right

let unsigned_of (t : It.t) : It.t = match t with I64 | U64 -> U64 | Size -> Size | _ -> U32

(* [fail] raises the mapping's error. *)
let failing fail fmt =
  Printf.ksprintf
    (fun s ->
      fail (Pp.strbrk s);
      assert false)
    fmt

let resolve ~fail ~headers ~constructs ~arg ~ty ~arg_type ~result_type (body : Cpp.term) : t =
  let failf fmt = failing fail fmt in
  let plain = Mapping_validate.no_hole ~fail in
  (* [<numeric>] declares the saturating functions ([crane::saturating_add]
     calls one). *)
  let saturates () =
    if not (List.mem "numeric" headers) then
      failf "operation_cpp saturates, which needs <numeric>; list \"numeric\" in operation_headers."
  in
  let rec go env (e : Cpp.term) : t =
    let go' = go env in
    match e with
    | Arg x -> Arg (arg x)
    | Int_lit (t, v) ->
      if not (It.fits t v) then failf "operation_cpp writes the literal %s, which is not a %s." (Z.to_string v) (It.spelling t);
      Lit (t, v)
    | Bool_lit b -> Bool_lit b
    | String_lit s ->
      if String.length s > Pstring.max_length_int then
        failf "operation_cpp writes a string literal of %d bytes, longer than a string can be." (String.length s);
      String_lit s
    | Unop (o, e) -> Unop (o, go' e)
    | Binop (((Add o | Sub o | Mul o) as op), a, b) when o <> Unchecked -> (
      let a = go' a and b = go' b in
      let plain = operator op in
      match o with
      | Wrapping -> (
        match (type_of ~arg_type a, type_of ~arg_type b) with
        | Some ta, Some tb when ta = tb -> (
          match (ta, It.signed ta) with
          | (U32 | U64 | Size), _ -> Binop (plain, a, b)
          | _, Some _ ->
            let u = Plan (Int (unsigned_of ta)) in
            Convert (Wrap, Plan (Int ta), Binop (plain, Convert (Wrap, u, a), Convert (Wrap, u, b)))
          | _, None -> failf "operation_cpp wraps an operation on char, whose signedness is the platform's." )
        | _ ->
          failf
            "operation_cpp applies a Wrapping operator to operands whose integer types Crane does not know \
             to be one type; write the conversions, or map the arguments' types to Int." )
      | Saturating ->
        saturates ();
        Saturating ((match op with Add _ -> Add_sat | Sub _ -> Sub_sat | _ -> Mul_sat), a, b)
      | Unchecked -> Binop (plain, a, b) )
    | Binop (o, a, b) ->
      let a = go' a in
      Binop (operator o, a, go' b)
    | Cond (c, a, b) ->
      let c = go' c in
      let a = go' a in
      Cond (c, a, go' b)
    | Convert (k, target, e) ->
      let t =
        match (k, target) with
        | (Exact | Wrap | Saturate), Int t -> Plan (Int t)
        | (Exact | Wrap | Saturate), Result_type -> (
          match result_type with
          | Some t -> Plan (Int t)
          (* Not known to be an integer type: converted as written, never
             folded. *)
          | None -> Result )
        | (Exact | Wrap | Saturate), _ ->
          failf "operation_cpp converts with Exact, Wrap or Saturate to a type that is not an Int; use Build."
        | To_enum, _ -> ty target
      in
      if k = Saturate then saturates ();
      Convert (k, t, go' e)
    | Call (f, ts, args) ->
      plain "the callee" f;
      Call (f, List.map ty ts, List.map go' args)
    | Method (e, m, args) ->
      plain "the method" m;
      let e = go' e in
      Method (e, m, List.map go' args)
    | Member (e, f) ->
      plain "the member" f;
      Member (go' e, f)
    | Index (e, i) ->
      let e = go' e in
      Index (e, go' i)
    | Build (t, args) -> Build (ty t, List.map go' args)
    | Enum_value (t, x) ->
      plain "the enumerator" x;
      Enum_value (ty t, x)
    | Let_in (x, v, b) -> go ((x, go' v) :: env) b
    | Var x -> (
      match List.assoc_opt x env with Some v -> v | None -> failf "operation_cpp names Var %s, which no LetIn binds." x )
    | Verbatim s ->
      plain "the Verbatim" s;
      Verbatim s
    | Construct_result -> (
      match constructs with
      | Some n -> Construct_result (List.init n (fun i -> Arg i))
      | None -> failf "an initialiser names ConstructResult, which only an operation's body can." )
  in
  go [] body

(* {1 Folding} *)

let saturating_callee = function
  | Add_sat -> Cpp_ir.Crane_rt.saturating_add
  | Sub_sat -> Cpp_ir.Crane_rt.saturating_sub
  | Mul_sat -> Cpp_ir.Crane_rt.saturating_mul

(* R4: the literal [a o b], [a] of type [ta] and [b] of type [tb], as C++
   computes it; [None] where the operator is not arithmetic, a comparison or
   a shift, where the platforms disagree on the result's type, or where C++
   leaves the result undefined (a signed overflow, a zero divisor, a shift
   count outside the promoted operand's width). *)
let fold_binop (o : Op.t) ((ta : It.t), a) ((tb : It.t), b) : t option =
  let pa = promote ta and pb = promote tb in
  match o with
  | Shift_left | Shift_right ->
    if Z.sign b < 0 || Z.geq b (Z.of_int (It.width pa)) then None
    else
      let r = if o = Shift_left then Z.shift_left a (Z.to_int b) else Z.shift_right a (Z.to_int b) in
      Option.map (fun r -> Lit (pa, r)) (It.wrap pa r)
  | And | Or | Assign -> None
  | Add | Subtract | Multiply | Divide | Modulo | Bit_and | Bit_or | Bit_xor | Less | Less_equal | Greater
  | Greater_equal | Equal | Not_equal -> (
    match common pa pb with
    | None -> None
    | Some c -> (
      (* Both operands are converted to [c] first: modulo two to its width
         where it is unsigned, exactly where it is signed (it then holds
         both). *)
      match (It.wrap c a, It.wrap c b) with
      | Some a, Some b -> (
        let value r =
          if It.signed c = Some true then if It.fits c r then Some (Lit (c, r)) else None
          else Option.map (fun r -> Lit (c, r)) (It.wrap c r)
        in
        let divides f = if Z.equal b Z.zero || value (Z.div a b) = None then None else value (f a b) in
        match o with
        | Add -> value (Z.add a b)
        | Subtract -> value (Z.sub a b)
        | Multiply -> value (Z.mul a b)
        (* Truncated toward zero, the remainder taking the dividend's
           sign, as [Z.div] and [Z.rem] are; [INT_MIN % -1] is as undefined
           as [INT_MIN / -1]. *)
        | Divide -> divides Z.div
        | Modulo -> divides Z.rem
        | Bit_and -> value (Z.logand a b)
        | Bit_or -> value (Z.logor a b)
        | Bit_xor -> value (Z.logxor a b)
        | Less -> Some (Bool_lit (Z.lt a b))
        | Less_equal -> Some (Bool_lit (Z.leq a b))
        | Greater -> Some (Bool_lit (Z.gt a b))
        | Greater_equal -> Some (Bool_lit (Z.geq a b))
        | Equal -> Some (Bool_lit (Z.equal a b))
        | Not_equal -> Some (Bool_lit (not (Z.equal a b)))
        | Shift_left | Shift_right | And | Or | Assign -> None )
      | _ -> None ) )

(* R4 for a unary operator on the literal [v] of type [t]. *)
let fold_unop (o : Cpp.unop) ((t : It.t), v) : t option =
  let p = promote t in
  let value r =
    if It.signed p = Some true then if It.fits p r then Some (Lit (p, r)) else None
    else Option.map (fun r -> Lit (p, r)) (It.wrap p r)
  in
  match o with
  | Neg -> value (Z.neg v)
  | Bit_not -> value (Z.lognot v)
  | Not -> Some (Bool_lit (Z.equal v Z.zero))

let rec fold ~fail ~arg_type ?arg_literal (e : t) : t =
  let implicit = implicit ~fail ~arg_type ?arg_literal in
  let fold = fold ~fail ~arg_type ?arg_literal in
  let arg_literal i = match arg_literal with Some f -> f i | None -> None in
  let type_of = type_of ~arg_type in
  let literal (e : t) =
    match e with
    | Lit (t, v) -> Some (t, v)
    | Arg i -> (
      match (arg_type i, arg_literal i) with Some t, Some v when It.fits t v -> Some (t, v) | _ -> None )
    | _ -> None
  in
  (* The truth value of a condition that is a literal. *)
  let truth (e : t) = match (e, literal e) with Bool_lit b, _ -> Some b | _, Some (_, v) -> Some (not (Z.equal v Z.zero)) | _ -> None in
  match e with
  | Convert (k, target, inner) -> (
    let inner = fold inner in
    (* R3: an Exact conversion to a type holding every value of its
       operand's type, under another conversion, converts nothing. *)
    let rec strip (inner : t) =
      match inner with
      | Convert (Exact, Plan (Int b), e') -> (
        match type_of e' with Some te when It.includes b te -> strip e' | _ -> inner )
      | _ -> inner
    in
    let inner = match k with To_enum -> inner | _ -> strip inner in
    match (target, literal inner) with
    (* R1: a literal converted is a literal of the target type. *)
    | Plan (Int t'), Some (_, v) -> (
      match k with
      | Exact ->
        if It.fits t' v then Lit (t', v)
        else
          failing fail "operation_cpp converts the literal %s with Exact to %s, which does not hold it."
            (Z.to_string v) (It.spelling t')
      | Wrap -> ( match It.wrap t' v with Some v' -> Lit (t', v') | None -> Convert (k, target, inner) )
      | Saturate -> Lit (t', It.saturate t' v)
      | To_enum -> Convert (k, target, inner) )
    (* R2: a conversion to the type its operand has is its operand. *)
    | Plan (Int t'), None when k <> To_enum && type_of inner = Some t' -> inner
    | _ -> Convert (k, target, inner) )
  | Arg _ | Lit _ | Bool_lit _ | String_lit _ | Verbatim _ | Enum_value _ | Construct_result _ -> e
  | Unop (o, a) -> (
    let a = fold a in
    match (o, a, literal a) with
    | Not, Bool_lit b, _ -> Bool_lit (not b)
    | _, _, Some l -> Stdlib.Option.value (fold_unop o l) ~default:(Unop (o, a))
    | _ -> Unop (o, a) )
  | Binop (o, a, b) -> (
    let a = fold a in
    let b = fold b in
    match (literal a, literal b) with
    | Some la, Some lb -> Stdlib.Option.value (fold_binop o la lb) ~default:(Binop (o, a, b))
    | _ -> (
      match (o, truth a, truth b) with
      | And, Some x, Some y -> Bool_lit (x && y)
      | Or, Some x, Some y -> Bool_lit (x || y)
      | _ -> Binop (o, a, b) ) )
  | Saturating (o, a, b) -> (
    let a = fold a in
    let b = fold b in
    match (literal a, literal b) with
    (* R4: clamped to the operands' one type; [char] is not an operand
       [crane::saturating_add] takes. *)
    | Some (ta, x), Some (tb, y) when ta = tb && ta <> Char ->
      let r = match o with Add_sat -> Z.add x y | Sub_sat -> Z.sub x y | Mul_sat -> Z.mul x y in
      Lit (ta, It.saturate ta r)
    | _ -> Saturating (o, a, b) )
  | Cond (c, a, b) -> (
    let c = fold c in
    let a = fold a in
    let b = fold b in
    match truth c with
    | None -> Cond (c, a, b)
    | Some taken -> (
      (* R5: a conditional on a literal is the branch it takes, at the
         conditional's type: the branches' one type, or the type the usual
         arithmetic conversions bring two integer types to, the taken branch
         converted to it as C++ converts it. *)
      let x = if taken then a else b in
      match (type_of a, type_of b) with
      | Some ta, Some tb -> (
        let tx = if taken then ta else tb in
        match if ta = tb then Some ta else common (promote ta) (promote tb) with
        | Some t when t = tx -> x
        | Some t -> fold (Convert (Wrap, Plan (Int t), x))
        | None -> Cond (c, a, b) )
      | _ -> (
        match (a, b) with
        | Bool_lit _, Bool_lit _ -> x
        | Enum_value (ta, _), Enum_value (tb, _) when ta = tb -> x
        | _ when a = b -> x
        | _ -> Cond (c, a, b) ) ) )
  | Call (f, (_ :: _ as ts), args) -> Call (f, ts, List.map implicit args)
  | Call (f, ts, args) -> Call (f, ts, List.map fold args)
  | Method (r, m, args) ->
    let r = fold r in
    Method (r, m, List.map fold args)
  | Member (r, f) -> Member (fold r, f)
  | Index (r, i) ->
    let r = fold r in
    Index (r, fold i)
  | Build (t, args) -> Build (t, List.map implicit args)

(* R6: an argument a constructor, or a call stating its template arguments,
   converts to its parameter, [Exact] to a type holding every value of its
   operand's type, is the operand; a literal so converted, the [int]
   literal C++ converts.  An argument's conversion is decided at the use,
   which knows whether it is a literal. *)
and implicit ~fail ~arg_type ?arg_literal (e : t) : t =
  let fold = fold ~fail ~arg_type ?arg_literal in
  match e with
  | Convert (Exact, Plan (Int t), inner) -> (
    let inner = fold inner in
    let literal =
      match (inner, arg_literal) with
      | Lit (_, v), _ -> Some v
      | Arg i, Some arg_literal -> ( match (arg_type i, arg_literal i) with Some t', Some v when It.fits t' v -> Some v | _ -> None )
      | _ -> None
    in
    match (literal, type_of ~arg_type inner) with
    | Some v, _ when It.fits t v && It.fits I32 v -> Lit (I32, v)
    | None, Some te when It.includes t te && (match inner with Arg _ -> Option.has_some arg_literal | _ -> true) -> inner
    | _ -> fold e )
  | e -> fold e

(* {1 Arguments} *)

let splices e i =
  let rec count acc (e : t) =
    match e with
    | Arg j -> if j = i then acc + 1 else acc
    | Lit _ | Bool_lit _ | String_lit _ | Verbatim _ | Enum_value _ -> acc
    | Unop (_, a) | Convert (_, _, a) | Member (a, _) -> count acc a
    | Binop (_, a, b) | Saturating (_, a, b) | Index (a, b) -> count (count acc a) b
    | Cond (c, a, b) -> count (count (count acc c) a) b
    | Call (_, _, args) | Build (_, args) | Construct_result args -> List.fold_left count acc args
    | Method (r, _, args) -> List.fold_left count (count acc r) args
  in
  count 0 e

let written_names e =
  let rec of_type (t : Mapping_plan.type_expr) acc =
    match t with
    | Name s | Verbatim s -> s :: acc
    | Int t -> It.spelling t :: acc
    | Apply (s, args) ->
      List.fold_left (fun acc -> function Mapping_plan.Type t -> of_type t acc | Value v -> v :: acc) (s :: acc) args
    | Pointer t | Const t | Boxed (_, t) -> of_type t acc
    | Parameter _ -> acc
  in
  let ty t acc = match t with Result -> acc | Plan t -> of_type t acc in
  let rec go acc (e : t) =
    match e with
    | Arg _ | Lit _ | Bool_lit _ | String_lit _ -> acc
    | Verbatim s -> s :: acc
    | Unop (_, a) | Member (a, _) -> go acc a
    | Binop (_, a, b) | Index (a, b) -> go (go acc a) b
    | Saturating (o, a, b) -> go (go (saturating_callee o :: acc) a) b
    | Cond (c, a, b) -> go (go (go acc c) a) b
    | Convert (k, t, a) -> go (ty t (Cpp_ir.Integer_conversion.cast k :: acc)) a
    | Call (f, ts, args) -> List.fold_left go (List.fold_right ty ts (f :: acc)) args
    | Method (r, _, args) -> List.fold_left go (go acc r) args
    | Build (t, args) -> List.fold_left go (ty t acc) args
    | Enum_value (t, _) -> ty t acc
    (* What the result type's construction writes is the type's. *)
    | Construct_result args -> List.fold_left go acc args
  in
  List.rev (go [] e)

(* {1 Text} *)

let type_text = function
  | Result -> "%ret"
  | Plan e -> Mapping_plan.text_of_type_expr e

let rec text (e : t) : string =
  let list es = String.concat ", " (List.map text es) in
  let types ts = match ts with [] -> "" | _ -> "<" ^ String.concat ", " (List.map type_text ts) ^ ">" in
  match e with
  | Arg i -> Printf.sprintf "%%a%d" i
  | Lit (t, v) -> if Z.sign v < 0 then "(" ^ It.spell_literal t v ^ ")" else It.spell_literal t v
  | Bool_lit b -> if b then "true" else "false"
  | String_lit s -> Cpp_ir.String_literal.quote s
  | Unop (o, a) -> "(" ^ (match o with Neg -> "-" | Not -> "!" | Bit_not -> "~") ^ text a ^ ")"
  | Binop (o, a, b) -> "(" ^ operand o ~right:false a ^ " " ^ Op.spelling o ^ " " ^ operand o ~right:true b ^ ")"
  | Saturating (o, a, b) -> saturating_callee o ^ "(" ^ list [a; b] ^ ")"
  | Cond (c, a, b) -> "(" ^ text c ^ " ? " ^ text a ^ " : " ^ text b ^ ")"
  | Convert (k, t, a) -> Cpp_ir.Integer_conversion.cast k ^ "<" ^ type_text t ^ ">(" ^ text a ^ ")"
  | Call (f, ts, args) -> f ^ types ts ^ "(" ^ list args ^ ")"
  | Method (r, m, args) -> receiver r ^ "." ^ m ^ "(" ^ list args ^ ")"
  | Member (r, f) -> receiver r ^ "." ^ f
  | Index (r, i) -> receiver r ^ "[" ^ text i ^ "]"
  | Build (t, args) -> type_text t ^ "(" ^ list args ^ ")"
  | Enum_value (t, x) -> type_text t ^ "::" ^ x
  | Verbatim s -> s
  | Construct_result args -> "%ret(" ^ list args ^ ")"

(* An operand of [o], parenthesised (by [text]) unless it is an operator
   binding tighter than [o], or as tight on the left. *)
and operand o ~right e =
  match e with
  | Binop (o', a, b) ->
    let p = Op.precedence o and p' = Op.precedence o' in
    if p' > p || (p' = p && not right) then operand o' ~right:false a ^ " " ^ Op.spelling o' ^ " " ^ operand o' ~right:true b
    else text e
  | _ -> text e

(* An argument's hole is parenthesised where a member access follows it
   ({!Cpp_ir.Written.spliced_in_parentheses}). *)
and receiver = function
  | Arg i -> Printf.sprintf "%%a%d" i
  | (Unop _ | Binop _ | Saturating _ | Cond _ | Convert _ | Call _ | Method _ | Member _ | Index _ | Build _ | Enum_value _
    | Construct_result _ ) as e ->
    text e
  | e -> "(" ^ text e ^ ")"

(* The text of a whole body: a template is spliced as an operand of the
   lowest precedence, so its outermost operator needs no parentheses. *)
let text e =
  match e with
  | Binop (o, a, b) -> operand o ~right:false a ^ " " ^ Op.spelling o ^ " " ^ operand o ~right:true b
  | e -> text e
