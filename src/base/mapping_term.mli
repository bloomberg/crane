(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An operation mapping's structured body ([Structured], a
    [Crane.Cpp.Term]) compiled: its arguments resolved to the positions a
    call supplies them at, its [LetIn]s substituted, its types resolved, and
    its [Wrapping] and [Saturating] operators spelled.

    Conversions are folded where the types and literals are known:
    {ul
    {- R1: a conversion of an integer literal is the literal of the target
       type, its value converted ([Wrap] modulo two to the width,
       [Saturate] clamped); an [Exact] one that does not fit is the
       mapping's error;}
    {- R2: a conversion to the integer type its operand has is the operand;}
    {- R3: [Convert k A (Convert Exact B e)] is [Convert k A e] where [B]
       holds every value of [e]'s type.  Never through [Wrap];}
    {- R6: an argument of a constructor ([Build]), or of a call stating its
       template arguments, converted [Exact] to a type holding every value
       of its operand's type is the operand, and a literal so converted
       that is an [int] the [int] literal: C++ converts either to the
       parameter, losing nothing.}}
    Operators are folded where every operand is a literal of a known type,
    with C++'s exact semantics for that type:
    {ul
    {- R4: an arithmetic, bitwise, shift, comparison or saturating operator
       is its result, a literal of the type C++ gives it (a [bool] for a
       comparison); never where C++ leaves the result undefined (a signed
       overflow, a zero divisor, a shift count outside the width) or the
       platforms disagree on the result's type;}
    {- R5: a conditional whose condition is a literal is the branch it
       takes, converted to the conditional's type where the branches' types
       differ; kept where the branches' types are not known.}}
    This is the one place a structured body is simplified: at compile time,
    and again at each use, where an argument a use supplies as a literal is
    a literal ([2 ? x / 2 : 0] is [x / 2]).
    An argument's integer type is known where its mapped type's canonical
    type is written [Int t] ({!Mapping_plan.integer}). *)

open Mapping_descriptor

type ty =
  | Result  (** the type the use yields *)
  | Plan of Mapping_plan.type_expr  (** [Parameter i] is the call's type argument [i] *)

(** A saturating operator, [crane::saturating_add], [crane::saturating_sub],
    [crane::saturating_mul] (saturating.h, over [<numeric>]). *)
type saturating = Add_sat | Sub_sat | Mul_sat

type t =
  | Arg of int  (** the argument at this position among a call's *)
  | Lit of Cpp_ir.Integer_type.t * Z.t
  | Bool_lit of bool
  | String_lit of string
  | Unop of Cpp.unop * t
  | Binop of Cpp_ir.Binary_operator.t * t * t
      (** C++'s operator: a [Wrapping] one is resolved into conversions *)
  | Saturating of saturating * t * t  (** a [Saturating] operator, on operands of one type *)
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
      (** the result type's construction for the operation
          ([ConstructResult]), from every argument of the operation in
          order, spelled at a use by the most specific
          [CanonicalConstructions] instance at the type it yields *)
  | Local of string  (** a local a statement around it declares *)
  | Invoke of t * t list  (** the call of a value *)

(** A statement of a body, as [Crane.Cpp.Stmt].  Within a body every local
    has a name of its own, and a [Return] is the last statement of a path. *)
type stmt =
  | Declare of string * ty * t list
  | Bind of string * t
  | Init of string * ty * t
  | Assign of t * t
  | Do of t
  | If of t * stmt list * stmt list
  | While of t * stmt list
  | Block of stmt list
  | Throw of ty * t list
  | Return of t

(** The C++ function a saturating operator calls. *)
val saturating_callee : saturating -> string

(** The integer type of [e], where every platform agrees on it. *)
val type_of : arg_type:(int -> Cpp_ir.Integer_type.t option) -> t -> Cpp_ir.Integer_type.t option

(** [body] compiled and checked, the one checker of a structured body:
    [arg x] is the position of argument [x], [ty] resolves a type; [fail]
    reports the mapping's error.  A literal is in its type's range, a [Var]
    is bound by a [LetIn] around it, [Exact], [Wrap] and [Saturate] convert
    to an [Int], the text it writes (a callee, a member, a [Verbatim]) names
    no template hole, and where it saturates [headers] lists [<numeric>].
    [constructs] is the operation's arity where [body] may name
    [ConstructResult] (an operation's body), [None] where it may not (an
    initialiser). *)
val resolve :
  fail:(Pp.t -> unit) ->
  headers:string list ->
  constructs:int option ->
  arg:(string -> int) ->
  ty:(Cpp.type_expr -> ty) ->
  arg_type:(int -> Cpp_ir.Integer_type.t option) ->
  result_type:Cpp_ir.Integer_type.t option ->
  Cpp.term ->
  t

(** A statement body compiled as {!resolve} compiles a term, its locals
    checked to be C++ identifiers declared once.  A path ends in a [Return]
    or a [Throw], unless the operation yields [unit] ([yields_unit]) and no
    path returns. *)
val resolve_statements :
  fail:(Pp.t -> unit) ->
  headers:string list ->
  constructs:int option ->
  arg:(string -> int) ->
  ty:(Cpp.type_expr -> ty) ->
  arg_type:(int -> Cpp_ir.Integer_type.t option) ->
  result_type:Cpp_ir.Integer_type.t option ->
  yields_unit:bool ->
  Cpp.stmt list ->
  stmt list

(** Whether a path of the statements ends without a [Return] or [Throw]. *)
val falls_through : stmt list -> bool

(** Whether a path of the statements ends in a [Return]. *)
val returns : stmt list -> bool

(** [e] with R1-R6 applied bottom up.  [arg_literal i] is the value of the
    argument at position [i] where a use supplies a literal. *)
val fold :
  fail:(Pp.t -> unit) ->
  arg_type:(int -> Cpp_ir.Integer_type.t option) ->
  ?arg_literal:(int -> Z.t option) ->
  t ->
  t

(** Every term of the statements folded. *)
val fold_statements :
  fail:(Pp.t -> unit) ->
  arg_type:(int -> Cpp_ir.Integer_type.t option) ->
  ?arg_literal:(int -> Z.t option) ->
  stmt list ->
  stmt list

(** The C++ names [e] writes outside its string literals, in its own text:
    callees, casts, the types it names, its [Verbatim]s.  What a header check
    reads. *)
val written_names : t -> string list

val written_names_of_statements : stmt list -> string list

(** How many times [e] names the argument at position [i]. *)
val splices : t -> int -> int

(** As {!splices}, where more than one says that the argument must be
    evaluated ahead of the statements: a mention in a branch, a loop, or
    after a statement that does something counts twice. *)
val statement_splices : stmt list -> int -> int

(** [e] in the term-template vocabulary ([%aN], [%tN], [%ret]), an operator's
    operand parenthesised unless it binds tighter: what the readers of a
    mapping's text read. *)
val text : t -> string

(** The statements in the same vocabulary, less [%ret]: read for the type
    arguments they name, never parsed back into statements. *)
val text_of_statements : stmt list -> string
