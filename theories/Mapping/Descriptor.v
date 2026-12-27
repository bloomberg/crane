(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Typed mapping descriptors (documented in the Reference Manual, Typed
    mappings).

    The data a typed mapping is written in: inductive types and records.  A
    mapping is an instance of [TypeMapping T] for a source type, or of
    [OperationMapping (Ref source)] for a source operation; importing the
    file that exports an instance selects it.  The plugin reads a descriptor
    after reducing it, so a descriptor may be computed by Rocq functions
    ([Crane.Mapping.Cpp] has a few for operation bodies).

    Names.  The structured C++ type grammar lives in the nested module
    [Crane.Cpp], so its constructors carry that prefix:
    [Crane.Cpp.Name], [Crane.Cpp.Apply], [Crane.Cpp.SourceType],
    [Crane.Cpp.StoredComponent], [Crane.Cpp.Pointer], [Crane.Cpp.Const],
    [Crane.Cpp.UnsafeVerbatim], [Crane.Cpp.TypeArg], [Crane.Cpp.ValueArg]
    (fully qualified: [Crane.Mapping.Descriptor.Crane.Cpp.Name], ...), and so
    does the grammar of an operation's body, [Crane.Cpp.Term]; a mapping file
    may [Import Crane.Cpp] to write them unqualified.  Everything else is at
    the top level of this file.

    Operation bodies.  An operation's C++ is a [Crane.Cpp.Term] (the
    [Structured] construction) wherever the grammar can say it, so that Crane
    sees the arithmetic and conversions in it: it folds a conversion of a
    literal into a literal of the target type, drops a conversion to the type
    the operand already has, and drops an [Exact] conversion to a type wide
    enough for the operand under another conversion.  [Expr] text is the
    escape hatch for what the grammar does not cover (lambdas).  A body of
    several statements is a list of [Crane.Cpp.Stmt] (the [Statements]
    construction).  An integer literal is a [Z] of an [IntType], in its range.

    Selection.  Of the active instances that apply to a type or an
    operation, the most specific is chosen: the one whose pattern is an
    instance of every other's (each other's pattern, its holes evars,
    unifies with it, its holes held rigid) and none of whose patterns is an
    instance of its own -- [TypeMapping (array bool)] over
    [TypeMapping (array A)], [LocalStorage] and [CanonicalConstructions]
    likewise.  Where none is, it is
    an error; instance priority is never consulted.  A [TypeMapping] for
    particular type arguments of a head must agree with the head's generic
    one on everything but its C++ spellings.

    Every string is a [PrimString.string]; a mapping file opens
    [pstring_scope] to write string literals inside lists.

    Implicit arguments.  [ReadViews], [ReadWriteViews], [MaterialiseView]
    and [BorrowOnly] take the mapped type implicitly; [NoViews] takes it
    explicitly, as in [NoViews Example]. *)
From Corelib Require Import PrimString BinNums.

(** A Rocq declaration by identity.  The plugin keeps the argument of [Ref]
    as a reference and never unfolds it. *)
Inductive Declaration : Type :=
| Ref : forall {T : Type}, T -> Declaration.

Module Crane.
(** The structured C++ grammar: types ([TypeExpr]) and operation bodies
    ([Term]). *)
Module Cpp.

(** The C++ integer types: [int8_t] ... [uint64_t], [std::size_t], [char],
    [unsigned char].  [Size] and [U64] are distinct types (they are on
    macOS), and [Char]'s signedness is the platform's. *)
Inductive IntType : Type :=
| I8 | I16 | I32 | I64 | U8 | U16 | U32 | U64 | Size | Char | UChar.

(** A structured C++ type: pointers and const qualification are nodes, so
    they print with correct declarator binding.  [Int], [Bool] and
    [Float64] are the built-in types; a canonical type written [Int] lets
    Crane know an operation's argument is that integer type.  [SourceType T]
    is the C++ type Crane chooses for the mapped type's parameter [T] (a
    type, or a type family such as an event family).  [ResultType]
    is the type a use of an operation yields, and [TypeParameter x] the
    type an operation's type parameter [x] is instantiated at (both only in
    an operation's body).  [BoxedComponent c box], in a canonical type, is
    the component [c], or [box] (naming the element [StoredComponent c])
    where the element is an inductive recursive through the mapped type:
    a container C++ needs its element complete to name ([immer] containers)
    holds such an element boxed.  A constructor's [%stored(c)] is boxed the
    same way; a view's and a projection's are not. *)
Inductive TypeExpr : Type :=
| Name (qualified_name : string)
| Apply (qualified_name : string) (arguments : list TypeArgument)
| SourceType {K : Type} (T : K)
| StoredComponent (name : string)
| Pointer (pointee : TypeExpr)
| Const (inner : TypeExpr)
| UnsafeVerbatim (cpp : string)
| Int (t : IntType)
| Bool
| Float64
| ResultType
| TypeParameter (name : string)
| BoxedComponent (name : string) (box : TypeExpr)

with TypeArgument : Type :=
| TypeArg (type_argument : TypeExpr)
| ValueArg (value_argument : string).

(** How a value is converted to an integer type: [Exact] asserts the value
    is preserved (the mapping's claim, not checked); [Wrap] reduces it
    modulo two to the target's width, as C++ converts an integer;
    [Saturate] clamps it to the target's range ([crane::saturating_cast]);
    [ToEnum] converts to an enumeration. *)
Inductive Conversion : Type :=
| Exact | Wrap | Saturate | ToEnum.

(** What an arithmetic operator does on overflow: what C++ does
    ([Unchecked]), wrap modulo two to the width, or saturate
    ([crane::saturating_add] ...). *)
Inductive Overflow : Type :=
| Unchecked | Wrapping | Saturating.

(** C++'s binary operators; an arithmetic operator carries its overflow
    behaviour, and [Shl]/[Shr] are [<<]/[>>]. *)
Inductive BinOp : Type :=
| Add (overflow : Overflow)
| Sub (overflow : Overflow)
| Mul (overflow : Overflow)
| Div | Mod
| Less | LessEq | Greater | GreaterEq | Equal | NotEqual
| And | Or
| BitAnd | BitOr | BitXor | Shl | Shr.

(** [-e], [!e], [~e], [*e] and [&e]; a member or method of a [Deref] is written
    with [->]. *)
Inductive UnOp : Type :=
| Negate | Not | BitNot | Deref | AddressOf.

(** An operation's C++ body.  [Arg x] is the contract's argument [x], each
    evaluated once however often the body names it; [LetIn x v b] names [v]
    as [Var x] in [b] (by substitution: [v] is written at each use).
    [Call f ts args] is [f<ts>(args)], [Invoke f args] the call [f(args)] of
    a value, [Method e m args] is [e.m(args)],
    [Build t args] is [t(args)], [EnumValue t c] is [t::c].  [Verbatim] is
    C++ text naming no argument.  [ConstructResult] is the value of the
    result type that the type's [CanonicalConstructions] instance, the most
    specific at the type a use yields, builds for this operation: an
    operation creating a value whose C++ type depends on the type arguments
    ([std::vector<A>], but [std::valarray<bool>]) leaves the spelling to the
    type (only in an operation's body). *)
(* Registering an All scheme for the container would change the generated
   eliminators of this nested type; keep the non-nested ones. *)
#[warnings="-register-all"]
Inductive Term : Type :=
| Arg (name : string)
| IntLit (t : IntType) (value : Z)
| BoolLit (value : bool)
| StringLit (value : string)
| Unop (op : UnOp) (operand : Term)
| Binop (op : BinOp) (lhs rhs : Term)
| Cond (condition then_ else_ : Term)
| Convert (how : Conversion) (target : TypeExpr) (operand : Term)
| Call (callee : string) (type_arguments : list TypeExpr) (arguments : list Term)
| Method (receiver : Term) (name : string) (arguments : list Term)
| Member (object : Term) (field : string)
| Index (object index : Term)
| Build (type_ : TypeExpr) (arguments : list Term)
| EnumValue (type_ : TypeExpr) (name : string)
| LetIn (name : string) (value body : Term)
| Var (name : string)
| Verbatim (cpp : string)
| ConstructResult
| Invoke (callee : Term) (arguments : list Term).

(** A statement of an operation's C++ body.  [Declare x t args] is
    [t x(args);] ([t x;] with no argument), [Init x t v] is [t x = v;] and
    [Bind x v] is [auto x = v;]; each names a local the statements after it,
    in the same list and nested in it, read as [Var x].  [Assign a v] is [a = v;], [Do e] is [e;], [If c a b]
    and [While c b] are C++'s, and [Throw t args] is [throw t(args);].
    [Block b] is [{ b }]: what [b] declares is destroyed at its end, as a
    file to close must be.  [Return v] gives the operation's result, and
    ends every path of a body whose operation has one, where a [Throw] or a
    [While (BoolLit true)] does not: it is never inside a loop or followed by
    another statement.

    A body is not a function's: Crane writes it in place, where its result
    is declared, returned or discarded, and as an immediately invoked lambda
    only inside a larger expression.  So a local not in a [Block] lives as
    long as the scope the operation is used in, and is renamed where its
    name is taken. *)
#[warnings="-register-all"]
Inductive Stmt : Type :=
| Declare (name : string) (type_ : TypeExpr) (arguments : list Term)
| Bind (name : string) (value : Term)
| Init (name : string) (type_ : TypeExpr) (value : Term)
| Assign (target value : Term)
| Do (value : Term)
| If (condition : Term) (then_ else_ : list Stmt)
| While (condition : Term) (body : list Stmt)
| Block (body : list Stmt)
| Throw (type_ : TypeExpr) (arguments : list Term)
| Return (value : Term).

End Cpp.
End Crane.

(** How a value is created: an expression, or an initialiser of the owning
    [%result] slot followed by a body; for an operation, a structured body,
    a term or statements; for a constructor of an event family, statements,
    whose [Arg "N"] is its field [N].  [Unsupported why], for an operation:
    there is none, and a program using it is refused, with [why]. *)
Inductive Construction : Type :=
| Expr (cpp : string)
| WithBody (initialiser body : string)
| Structured (body : Crane.Cpp.Term)
| Statements (body : list Crane.Cpp.Stmt)
| Unsupported (why : string).

(** What a copy costs: [BitCopy] a scalar or raw handle, [RetainIdentity] a
    shared identity (as [shared_ptr]), [DuplicateValue] an independent and
    possibly expensive copy (a container), [CopyComponents cs] what the named
    components cost (as [std::optional]), [UnknownCopy] nothing promised. *)
Inductive CopyModel : Type :=
| BitCopy
| RetainIdentity
| DuplicateValue
| CopyComponents (components : list string)
| UnknownCopy.

(** How a read takes a value: by value, by [const] reference, or by value
    exactly when every listed component is read by value. *)
Inductive ReadStyle : Type :=
| ReadByValue
| ReadByConstReference
| ReadByComponents (components : list string).

(** How a handle (a pointer-like value) is passed for a read or a write
    through it: by value, or by [const] reference to spare a reference-count
    update. *)
Inductive HandlePass : Type :=
| HandleByValue
| HandleByConstReference.

(** A parameter form, given directly: [T], [const T&], [T&], or C++ text
    ([ExactParameter], which warns). *)
Inductive PhysicalParameter : Type :=
| CanonicalByValue
| CanonicalByConstReference
| CanonicalByMutableReference
| ExactParameter (cpp : string).

(** The parameter form of each capability; [None] withholds writing or
    replacing. *)
Record ExplicitAccessSpec : Type := {
  explicit_read : PhysicalParameter;
  explicit_write : option PhysicalParameter;
  explicit_replace : option PhysicalParameter
}.

(** How the canonical value is read, written through and replaced: a value
    or a handle, read-only or mutable, or each form given explicitly. *)
Inductive AccessModel : Type :=
| ReadOnlyValue (read_style : ReadStyle)
| MutableValue (read_style : ReadStyle)
| ReadOnlyHandle (handle_pass : HandlePass)
| MutableHandle (handle_pass : HandlePass)
| ExplicitAccess (specification : ExplicitAccessSpec).

(** Whether copies are one value ([Structural]), alias one mutable identity
    ([Identity]), or neither is promised; independent of [CopyModel]. *)
Inductive ValueModel : Type :=
| Structural
| Identity
| Unspecified.

(** Who releases the resource: the C++ value itself ([NativeRAII]), a
    region, code outside the program, or explicit retain and release
    operations. *)
Inductive LifetimeModel : Type :=
| NativeRAII
| RegionOwned (region : Declaration)
| ExternallyOwned
| ManualShared (retain : Declaration) (release : Declaration).

(** How a generated inductive's destructor drains a field held in this
    container: [DrainWith] text over [%scrut] pushes each child with
    [%yield(e)]; [OrdinaryRelease] treats the field as a smart pointer. *)
Inductive ReleasePlan : Type :=
| OrdinaryRelease
| DrainWith (cpp : string).

(** A view that is only read, or one that is written through. *)
Inductive ViewMode : Type :=
| ReadOnlyView
| WritableView.

(** Where a view escapes (returned, stored, passed canonically):
    [MaterialiseView] builds an owning value from [%view], [BorrowOnly]
    refuses, for an owner with an identity. *)
Inductive ViewEscape (T : Type) : Type :=
| MaterialiseView (construction : Construction)
| BorrowOnly.
Arguments MaterialiseView {T} construction.
Arguments BorrowOnly {T}.

(** The read view of a type with literals (a string) is constructible from
    a C++ string literal, and from a literal and its length: a literal
    taken as the view is the view of the literal itself. *)
Record ViewSpec (T : Type) (mode : ViewMode) : Type := {
  view_headers : list string;
  view_cpp : Crane.Cpp.TypeExpr;
  (** [%value] is a live canonical lvalue or handle. *)
  view_from_canonical : string;
  view_escape : ViewEscape T
}.

(** No view, one read view, or a read view and a writable view with the
    conversion narrowing the second to the first. *)
Inductive Views (T : Type) : Type :=
| NoViews
| ReadViews
    (read_view : ViewSpec T ReadOnlyView)
| ReadWriteViews
    (read_view : ViewSpec T ReadOnlyView)
    (write_view : ViewSpec T WritableView)
    (read_from_write : string).
Arguments ReadViews {T} read_view.
Arguments ReadWriteViews {T} read_view write_view read_from_write.

(** A component's type: a parameter of the mapped type, or the type of
    field [field] (from 0, after the parameters) of a constructor. *)
Inductive ComponentType : Type :=
| KnownType (T : Type)
| FieldType (constructor : Declaration) (field : nat).

(** A named part of a value, whose C++ type templates write
    [%stored(name)]. *)
Record Component : Type := {
  component_name : string;
  component_type : ComponentType
}.

(** How a match binds a field: as a new owned value, a reference into the
    scrutinee, or a read view of the field. *)
Inductive Projection : Type :=
| OwnedProjection (cpp : string)
| CanonicalBorrowProjection (cpp : string)
| ReadViewProjection (cpp : string).

(** Whether a constructor's test and projections may read a view of the
    scrutinee ([PreferredObservation]) or need the canonical value. *)
Inductive ObservationRequirement : Type :=
| PreferredObservation
| CanonicalObservation.

(** How a match recognises a constructor: [case_test] over [%scrut], and a
    projection for each field index it binds. *)
Record ConstructorView : Type := {
  view_requirement : ObservationRequirement;
  case_test : string;
  case_fields : list (nat * Projection)
}.

(** How a constructor is built ([%aN] its argument [N]) and, if it can be
    matched, recognised. *)
Record ConstructorMapping : Type := {
  ctor_source : Declaration;
  ctor_build : Construction;
  ctor_view : option ConstructorView
}.

(** A match tests the constructor views in the order [AlgebraicInterface]
    lists them, and the last one listed needs no test: a view's test may
    assume the views listed before it failed. *)
Inductive TypeInterface : Type :=
| AbstractInterface
| AlgebraicInterface (constructors : list ConstructorMapping).

(** What a constructor does to a literal's value: 0, 1, successor, double,
    double plus one, or the value (or its negation) of a field of another
    inductive with numerals. *)
Inductive NumeralAction : Type :=
| NumeralZero
| NumeralOne
| NumeralSuccessor (field : nat)
| NumeralDouble (field : nat)
| NumeralDoublePlusOne (field : nat)
| NumeralIdentity (field : nat)
| NumeralNegate (field : nat).

(** The numeral action of one constructor. *)
Record NumeralCase : Type := {
  numeral_constructor : Declaration;
  numeral_action : NumeralAction
}.

(** How a literal is written: its digits between [prefix] and [suffix]
    (as [UINT64_C(3)]), or [callee] applied to its decimal string; or
    [ContextualIntegerToken]'s, as [IntegerToken]'s except where the type
    the literal is converted to is stated and is the literal's own (a
    declared variable's initialiser, a declared return type, an assignment
    to a variable of the type, an index, an operand of an arithmetic
    operator or a comparison whose other operand has the type): there an
    [int] literal is its bare digits ([3]), which convert to that type
    without changing what C++ computes.  The canonical type must be an
    integer type at least as wide as [int]. *)
Inductive NumeralEmitter : Type :=
| IntegerToken (prefix suffix : string)
| DecimalConstructor (callee : string)
| ContextualIntegerToken (prefix suffix : string).

(** How literals of [T] are read off constructors and written;
    [numeral_converters] are functions (as [Nat.of_num_uint]) whose calls
    Crane treats as numerals of [T]. *)
Record NumeralSpec (T : Type) : Type := {
  numeral_cases : list NumeralCase;
  numeral_emitter : NumeralEmitter;
  numeral_converters : list Declaration
}.

(** The mapping of a source type: its one canonical C++ type, and how its
    values are copied, accessed, viewed, built, matched and released. *)
Class TypeMapping (T : Type) : Type := {
  type_headers : list string;
  type_cpp : Crane.Cpp.TypeExpr;

  type_components : list Component;
  type_copy : CopyModel;
  type_access : AccessModel;
  type_views : Views T;

  type_interface : TypeInterface;
  type_model : ValueModel;
  type_lifetime : LifetimeModel;
  type_release : ReleasePlan;

  type_numerals : option (NumeralSpec T)
}.

(** How an operation uses an argument; it decides the parameter form the
    argument is passed in ([Read] may take a view, [ReadCanonical] may not,
    [Take] owns it, [Replace] may reseat the caller's value).  [Perform] is
    an action the C++ runs itself, as often as it likes: it is given
    suspended, a callable of no arguments, where any other action is
    performed by the time the C++ sees it. *)
Inductive InputUse : Type :=
| Ignore
| Read
| ReadCanonical
| Write
| WriteCanonical
| Take
| Replace
| OpaqueUse
| Perform.

(** One retained argument of an operation, [%arg(name)] in its template. *)
Record ArgumentSpec : Type := {
  argument_name : string;
  argument_use : InputUse
}.

(** A component reached from an argument through nested component names. *)
Record ComponentPath : Type := {
  path_argument : string;
  path_components : list string
}.

(** Whether a fresh identity's component is initialised from its source
    once or may be several times. *)
Inductive InitialMultiplicity : Type :=
| InitialiseOnce
| InitialiseMany.

(** A component of a fresh identity and the argument, if any, it is
    initialised from. *)
Record ComponentInitialiser : Type := {
  initial_component : string;
  initial_source_argument : option string;
  initial_multiplicity : InitialMultiplicity
}.

(** What a borrowed result is: a reference to the canonical value, a read
    view, or a writable view. *)
Inductive BorrowForm : Type :=
| CanonicalBorrow
| ReadViewBorrow
| WritableViewBorrow.

(** What an operation returns: a new value, a borrow of an argument's
    component, an argument's identity, a fresh identity, or unknown. *)
Inductive ResultSpec : Type :=
| ReturnValue
| ReturnBorrowed
    (form : BorrowForm)
    (origin : ComponentPath)
| ReturnSameIdentity
    (argument : string)
| ReturnFreshIdentity
    (initialisers : list ComponentInitialiser)
| ReturnOpaque.

(** What an operation does beyond its arguments' uses.
    [InvalidatesElementBorrows] is an element assignment, which leaves
    views valid; [InvalidatesViews] is a reallocation. *)
Inductive OperationFact : Type :=
| ReadsComponent (target : ComponentPath)
| WritesComponent (target : ComponentPath) (source_argument : option string)
| InvalidatesElementBorrows (target : ComponentPath)
| InvalidatesViews (target : ComponentPath)
| RetainsArgument (argument : string) (destination : ComponentPath)
| ReleasesIdentity (argument : string)
| ExternalEffect (name : string).

(** An operation's contract.  A [PureOperation] may not write, replace,
    return a fresh identity, retain outside its result, release or have an
    external effect; an [OpaqueOperation] promises nothing. *)
Inductive OperationContract : Type :=
| PureOperation
    (arguments : list ArgumentSpec) (result : ResultSpec) (facts : list OperationFact)
| EffectfulOperation
    (arguments : list ArgumentSpec) (result : ResultSpec) (facts : list OperationFact)
| OpaqueOperation.

(** The mapping of a source operation, named by [Ref]. *)
Class OperationMapping (source : Declaration) : Type := {
  operation_headers : list string;
  operation_cpp : Construction;
  operation_contract : OperationContract
}.

(** How [initialised_by], an operation returning a fresh value, builds
    it: a structured body over the operation's arguments, named as in its
    contract, as its [operation_cpp] would be, naming each at most once and
    never [ConstructResult]. *)
Record OperationInitialiser : Type := {
  initialised_by : Declaration;
  initialiser : Crane.Cpp.Term
}.

(** A mapped identity type whose value may live in a local variable
    instead of its canonical owner, where it does not escape the function
    that creates it: every use is a view, none is stored, returned, passed
    as the canonical value or named under a closure that may outlive the
    function.  The local is of type [local_cpp] (over the type's
    components, as a canonical type is), what the canonical owner would
    own; it is initialised by the [local_constructions] entry of the
    operation creating the identity (an [OperationInitialiser]), and a creation by an operation with
    no entry keeps the canonical owner.  [local_view] spells either view
    of the local, [%value] being the local lvalue.

    A reference held by a [std::shared_ptr<A>] lives in an [A] local
    initialised from the value, its view [&%value]; an array held by a
    [std::shared_ptr<std::vector<A>>] in a [std::vector<A>] local, its view
    the vector itself, which converts to the [std::span] a callee takes. *)
Class LocalStorage (T : Type) : Type := {
  local_cpp : Crane.Cpp.TypeExpr;
  local_view : string;
  local_constructions : list OperationInitialiser
}.

(** How the operations creating a value of a mapped type build its
    canonical value, where the C++ depends on the type arguments the
    instance applies to: an operation whose body is (or contains)
    [ConstructResult] is lowered, at a use, to the entry for it of the most
    specific instance at the type the use yields, which must name every
    argument of the operation exactly once.  Selection is that of
    [TypeMapping] (the file's header), so an instance for particular type
    arguments ([array bool]) spells the construction of the canonical type
    its [TypeMapping] chose for them.

    An array of [n] copies of [d] is
    [std::make_shared<std::vector<A>>(n, d)], but
    [std::make_shared<std::valarray<bool>>(d, n)] for [bool]s: one
    operation, its body [ConstructResult], with an entry in each of two
    instances. *)
Class CanonicalConstructions (T : Type) : Type := {
  canonical_constructions : list OperationInitialiser
}.

(** How a value of a mapped type that is a number, but no C++ integer type
    (GMP's [mpz_class]), is read as one: [machine_integer] is the C++ of an
    unsigned integer of 64 bits or fewer with the value of [%value], an
    lvalue or a temporary of the canonical type.  An operation's structured
    body reads such an argument through it where C++ takes an integer: under
    a [Convert] to an integer type, and as the index of an [Index].  A value
    the integer does not hold is out of the operation's range, as one
    converted [Exact] is. *)
Class MachineInteger (T : Type) : Type := {
  machine_integer : string
}.

(** The plugin finds these inductives by the names below and reads
    constructors by their position, so the constructor order above is part of
    its interface. *)
Register Declaration as crane.mapping.Declaration.
Register Crane.Cpp.TypeExpr as crane.mapping.TypeExpr.
Register Crane.Cpp.TypeArgument as crane.mapping.TypeArgument.
Register Crane.Cpp.IntType as crane.mapping.IntType.
Register Crane.Cpp.Conversion as crane.mapping.Conversion.
Register Crane.Cpp.Overflow as crane.mapping.Overflow.
Register Crane.Cpp.BinOp as crane.mapping.BinOp.
Register Crane.Cpp.UnOp as crane.mapping.UnOp.
Register Crane.Cpp.Term as crane.mapping.Term.
Register Crane.Cpp.Stmt as crane.mapping.Stmt.
Register Construction as crane.mapping.Construction.
Register CopyModel as crane.mapping.CopyModel.
Register ReadStyle as crane.mapping.ReadStyle.
Register HandlePass as crane.mapping.HandlePass.
Register PhysicalParameter as crane.mapping.PhysicalParameter.
Register ExplicitAccessSpec as crane.mapping.ExplicitAccessSpec.
Register AccessModel as crane.mapping.AccessModel.
Register ValueModel as crane.mapping.ValueModel.
Register LifetimeModel as crane.mapping.LifetimeModel.
Register ReleasePlan as crane.mapping.ReleasePlan.
Register ViewMode as crane.mapping.ViewMode.
Register ViewEscape as crane.mapping.ViewEscape.
Register ViewSpec as crane.mapping.ViewSpec.
Register Views as crane.mapping.Views.
Register ComponentType as crane.mapping.ComponentType.
Register Component as crane.mapping.Component.
Register Projection as crane.mapping.Projection.
Register ObservationRequirement as crane.mapping.ObservationRequirement.
Register ConstructorView as crane.mapping.ConstructorView.
Register ConstructorMapping as crane.mapping.ConstructorMapping.
Register TypeInterface as crane.mapping.TypeInterface.
Register NumeralAction as crane.mapping.NumeralAction.
Register NumeralCase as crane.mapping.NumeralCase.
Register NumeralEmitter as crane.mapping.NumeralEmitter.
Register NumeralSpec as crane.mapping.NumeralSpec.
Register TypeMapping as crane.mapping.TypeMapping.
Register LocalStorage as crane.mapping.LocalStorage.
Register OperationInitialiser as crane.mapping.OperationInitialiser.
Register CanonicalConstructions as crane.mapping.CanonicalConstructions.
Register MachineInteger as crane.mapping.MachineInteger.
Register InputUse as crane.mapping.InputUse.
Register ArgumentSpec as crane.mapping.ArgumentSpec.
Register ComponentPath as crane.mapping.ComponentPath.
Register InitialMultiplicity as crane.mapping.InitialMultiplicity.
Register ComponentInitialiser as crane.mapping.ComponentInitialiser.
Register BorrowForm as crane.mapping.BorrowForm.
Register ResultSpec as crane.mapping.ResultSpec.
Register OperationFact as crane.mapping.OperationFact.
Register OperationContract as crane.mapping.OperationContract.
Register OperationMapping as crane.mapping.OperationMapping.
