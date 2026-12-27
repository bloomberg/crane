(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Helpers for writing operation mappings with structured bodies
    ([Crane.Cpp.Term], documented in [Descriptor.v]).  Plain functions: the
    plugin reduces a descriptor before reading it, so an instance defined
    with them reads as the descriptor they compute. *)
From Crane Require Import Mapping.Descriptor.
From Corelib Require Import PrimString BinNums.
From Stdlib Require Import List.
From Stdlib Require Export BinIntDef.
Import ListNotations Crane.Cpp.

(** A pure operation reading each argument named in [args], in order,
    returning a value computed by [body]. *)
Definition pure {d : Declaration} (headers : list string) (args : list string) (body : Term)
  : OperationMapping d :=
  {| operation_headers := headers;
     operation_cpp := Structured body;
     operation_contract :=
       PureOperation
         (map (fun x => {| argument_name := x; argument_use := Read |}) args)
         ReturnValue [] |}.

(** [e] as a [std::size_t], which holds its value. *)
Definition to_size (e : Term) : Term := Convert Exact (Int Size) e.

(** A literal of type [int]: the operand C++ converts to the other side's
    type, as an unsuffixed literal in C++ text is. *)
Definition lit (v : Z) : Term := IntLit I32 v.

(** [e] converted to the integer type [t], asserting [t] holds its value. *)
Definition exact (t : IntType) (e : Term) : Term := Convert Exact (Int t) e.

(** [e] converted to the integer type [t] as C++ converts integers:
    modulo two to the width of [t]. *)
Definition wrap (t : IntType) (e : Term) : Term := Convert Wrap (Int t) e.

(** [Nat.compare]'s and its kin's three-way result, by two comparisons. *)
Definition three_way (x y : Term) : Term :=
  Cond (Binop Less x y) (EnumValue ResultType "LT")
    (Cond (Binop Less y x) (EnumValue ResultType "GT") (EnumValue ResultType "EQ")).

(** What the std and BDE flavours of a mapping spell differently: the
    header and names of [min] and [max]. *)
Record Flavour : Type := {
  flavour_algorithm : string;
  flavour_min : string;
  flavour_max : string
}.

(** The standard library: [<algorithm>], [std::min], [std::max]. *)
Definition std_flavour : Flavour :=
  {| flavour_algorithm := "algorithm"%pstring; flavour_min := "std::min"%pstring;
     flavour_max := "std::max"%pstring |}.

(** BDE: [bsl_algorithm.h], [bsl::min], [bsl::max]. *)
Definition bde_flavour : Flavour :=
  {| flavour_algorithm := "bsl_algorithm.h"%pstring; flavour_min := "bsl::min"%pstring;
     flavour_max := "bsl::max"%pstring |}.

(** The contract arguments [args], each used as [use]. *)
Definition uses (use : InputUse) (args : list string) : list ArgumentSpec :=
  map (fun x => {| argument_name := x; argument_use := use |}) args.

(** An operation with an effect, reading each argument named in [args], in
    order, and returning a value computed by [body]. *)
Definition effect {d : Declaration} (headers : list string) (args : list string) (body : Term)
  : OperationMapping d :=
  {| operation_headers := headers;
     operation_cpp := Structured body;
     operation_contract := EffectfulOperation (uses Read args) ReturnValue [] |}.

(** An operation with an effect, reading each argument named in [args] in
    its canonical representation (text may use any member of it), whose
    C++ is any construction: [Expr] or [WithBody] text is for what [Term]
    and [Stmt] cannot say (lambdas). *)
Definition effect_cpp {d : Declaration} (headers : list string) (args : list string)
  (cpp : Construction) : OperationMapping d :=
  {| operation_headers := headers;
     operation_cpp := cpp;
     operation_contract := EffectfulOperation (uses ReadCanonical args) ReturnValue [] |}.

(** A pure operation building a value from the arguments named in [args],
    each taken (moved in at its last use), whose C++ is any construction. *)
Definition builds {d : Declaration} (headers : list string) (args : list string) (cpp : Construction)
  : OperationMapping d :=
  {| operation_headers := headers;
     operation_cpp := cpp;
     operation_contract := PureOperation (uses Take args) ReturnValue [] |}.

(** The identity on the argument [x], the arguments [before] and [after] it
    ignored: an injection or coercion that has no C++ of its own. *)
Definition pass_through {d : Declaration} (before : list string) (x : string) (after : list string)
  : OperationMapping d :=
  {| operation_headers := [];
     operation_cpp := Structured (Arg x);
     operation_contract :=
       PureOperation (uses Ignore before ++ uses ReadCanonical [x] ++ uses Ignore after) ReturnValue [] |}.

(** An operation with no C++: a program using it is refused, [why] saying
    what to do instead. *)
Definition unsupported {d : Declaration} (why : string) : OperationMapping d :=
  {| operation_headers := [];
     operation_cpp := Unsupported why;
     operation_contract := OpaqueOperation |}.

(** A dictionary, which is a C++ type: text naming the operation's type
    arguments [%tN].  A class whose one method is its definition has the
    method's arguments, [args], which the dictionary ignores. *)
Definition dictionary {d : Declaration} (headers : list string) (args : list string) (cpp : string)
  : OperationMapping d :=
  {| operation_headers := headers;
     operation_cpp := Expr cpp;
     operation_contract := PureOperation (uses Ignore args) ReturnValue [] |}.

(** A pure operation reading each argument named in [args] in its canonical
    representation, whose C++ is any construction. *)
Definition pure_cpp {d : Declaration} (headers : list string) (args : list string) (cpp : Construction)
  : OperationMapping d :=
  {| operation_headers := headers;
     operation_cpp := cpp;
     operation_contract := PureOperation (uses ReadCanonical args) ReturnValue [] |}.

(** An operation with an effect, its arguments used as [args] says, whose
    C++ is any construction. *)
Definition effect_args {d : Declaration} (headers : list string) (args : list ArgumentSpec)
  (cpp : Construction) : OperationMapping d :=
  {| operation_headers := headers;
     operation_cpp := cpp;
     operation_contract := EffectfulOperation args ReturnValue [] |}.

(** An abstract type mapped to [cpp]: read by value and copied bit by bit
    where [copy] is [BitCopy], else read by [const] reference. *)
Definition value_type {T : Type} (headers : list string) (cpp : TypeExpr) (copy : CopyModel)
  : TypeMapping T :=
  {| type_headers := headers;
     type_cpp := cpp;
     type_components := [];
     type_copy := copy;
     type_access :=
       ReadOnlyValue (match copy with BitCopy => ReadByValue | _ => ReadByConstReference end);
     type_views := NoViews T;
     type_interface := AbstractInterface;
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}.

(** The optional result where [condition] holds, else none. *)
Definition some_if (condition value : Term) : Stmt :=
  Return (Cond condition (Build ResultType [value]) (Build ResultType [])).

(** [operation] on [args] and an error code: [true] where it reports none. *)
Definition succeeds (operation : string) (args : list Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Do (Call operation [] (args ++ [Var "ec"]));
   Return (Unop Not (Var "ec"))]%pstring.

(** The constructor [d] of an event family, performed by the C++ [cpp],
    [%aN] its field [N]. *)
Definition event (d : Declaration) (cpp : string) : ConstructorMapping :=
  {| ctor_source := d; ctor_build := Expr cpp; ctor_view := None |}.

(** The constructor [d] of an event family, performed by the statements
    [body], [Arg "N"] its field [N]. *)
Definition event_statements (d : Declaration) (body : list Stmt) : ConstructorMapping :=
  {| ctor_source := d; ctor_build := Statements body; ctor_view := None |}.

(** An event family: it has no C++ type, an event being performed where it
    is triggered, so each constructor is the C++ that performs it
    ([event]). *)
Definition event_family {E : Type} (headers : list string) (ctors : list ConstructorMapping)
  : TypeMapping E :=
  {| type_headers := headers;
     type_cpp := Name "";
     type_components := [];
     type_copy := UnknownCopy;
     type_access := ReadOnlyValue ReadByConstReference;
     type_views := NoViews E;
     type_interface := AlgebraicInterface ctors;
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}.

(** * Arrays as standard containers *)

Local Open Scope pstring_scope.

(** A standard contiguous container an array's elements live in: its
    header, its name, and the order its fill constructor takes the count
    and the element in -- a standard sequence container ([std::vector]) the
    count first, [std::valarray], which is not one, the element first. *)
Record ArrayContainer : Type := {
  container_header : string;
  container_name : string;
  container_count_first : bool
}.

(** [std::vector], filled from (count, value). *)
Definition vector_container : ArrayContainer :=
  {| container_header := "vector"; container_name := "std::vector"; container_count_first := true |}.

(** [std::valarray], filled from (value, count): the container of [bool]s,
    whose [std::vector] packs them into bits no [std::span] can view. *)
Definition valarray_container : ArrayContainer :=
  {| container_header := "valarray"; container_name := "std::valarray"; container_count_first := false |}.

(** The elements of a fixed-size mutable array: the container [k] of the
    component [c]. *)
Definition array_of (k : ArrayContainer) (c : string) : TypeExpr :=
  Apply (container_name k) [TypeArg (StoredComponent c)].

(** The arguments of [k]'s fill constructor: [count] copies of [value]. *)
Definition fill_arguments (k : ArrayContainer) (count value : Term) : list Term :=
  if container_count_first k then [to_size count; value] else [value; to_size count].

(** The views of an array a [std::shared_ptr] owns, both borrow-only (a
    copy of the elements would be another array): [std::span<const c>] to
    read and [std::span<c>] to write, both taken as the container the
    handle owns, which converts to either span a callee takes. *)
Definition span_views {T : Type} (c : string) : Views T :=
  ReadWriteViews
    {| view_headers := ["span"];
       view_cpp := Apply "std::span" [TypeArg (Const (StoredComponent c))];
       view_from_canonical := "*%value";
       view_escape := BorrowOnly |}
    {| view_headers := ["span"];
       view_cpp := Apply "std::span" [TypeArg (StoredComponent c)];
       view_from_canonical := "*%value";
       view_escape := BorrowOnly |}
    (cat "std::span<const %stored(" (cat c ")>{%view}")).

(** An array with an identity, of elements of type [A]: a
    [std::shared_ptr] to the container [k] of them, a mutable handle passed
    by const reference, viewed by [span_views]. *)
Definition shared_array {T : Type} (k : ArrayContainer) (A : Type) : TypeMapping T :=
  {| type_headers := ["memory"; container_header k];
     type_cpp := Apply "std::shared_ptr" [TypeArg (array_of k "contents")];
     type_components := [{| component_name := "contents"; component_type := KnownType A |}];
     type_copy := RetainIdentity;
     type_access := MutableHandle HandleByConstReference;
     type_views := span_views "contents";
     type_interface := AbstractInterface;
     type_model := Identity;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}.

(** How [fill_op] ([n] copies of [def]) and [empty_op] (no element) build
    an array in the container [k]: what [build] makes of the container's
    constructor arguments. *)
Definition array_initialisers (k : ArrayContainer) (build : list Term -> Term) (fill_op empty_op : Declaration)
  : list OperationInitialiser :=
  [{| initialised_by := fill_op; initialiser := build (fill_arguments k (Arg "n") (Arg "def")) |};
   {| initialised_by := empty_op; initialiser := build [] |}].

(** A [shared_array] in the container [k] is created by [fill_op] and
    [empty_op] as a [std::make_shared] of the container. *)
Definition shared_array_constructions {T : Type} (k : ArrayContainer) (fill_op empty_op : Declaration)
  : CanonicalConstructions T :=
  {| canonical_constructions :=
       array_initialisers k (Call "std::make_shared" [array_of k "contents"]) fill_op empty_op |}.

(** A [shared_array] used only through its views where it is created is a
    local container [k], passed where a view is taken as it is. *)
Definition local_array {T : Type} (k : ArrayContainer) (fill_op empty_op : Declaration) : LocalStorage T :=
  {| local_cpp := array_of k "contents";
     local_view := "%value";
     local_constructions := array_initialisers k (Build (array_of k "contents")) fill_op empty_op |}.

(** An operation creating a [shared_array] of [n] copies of [def], built
    as the array's type at the use constructs it
    ([shared_array_constructions]). *)
Definition new_shared_array {d : Declaration} : OperationMapping d :=
  {| operation_headers := [];
     operation_cpp := Structured ConstructResult;
     operation_contract :=
       EffectfulOperation
         [{| argument_name := "n"; argument_use := Read |};
          {| argument_name := "def"; argument_use := Take |}]
         (ReturnFreshIdentity
            [{| initial_component := "contents";
                initial_source_argument := Some "def";
                initial_multiplicity := InitialiseMany |}])
         [] |}.

(** An operation creating an empty [shared_array], built as the array's
    type at the use constructs it. *)
Definition empty_shared_array {d : Declaration} : OperationMapping d :=
  {| operation_headers := [];
     operation_cpp := Structured ConstructResult;
     operation_contract := EffectfulOperation [] (ReturnFreshIdentity []) [] |}.

(** An array's size, read off either view, as the result's integer type:
    [arr.size()]. *)
Definition array_size {d : Declaration} : OperationMapping d :=
  {| operation_headers := [];
     operation_cpp := Structured (Convert Exact ResultType (Method (Arg "arr") "size" []));
     operation_contract := PureOperation [{| argument_name := "arr"; argument_use := Read |}] ReturnValue [] |}.
