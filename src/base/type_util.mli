(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Stateless predicates and transformations over two kinds of type: Core
   types ([Core.Type.t], the functional IR extraction builds) and CppIR types
   ([Cpp_ir.Lowered.Type.t], what lowering produces).  It provides type
   classification (erased / unit / void / list / prod / monadic / value
   types), arrow and codomain analysis, binder roles, type-variable
   substitution and erasure, template-parameter shape of a C++ signature, and
   constructor-name resolution.  It also exposes the constructor indices of
   Rocq's numeral types (positive, Z, decimal, hex, signed) so that literal
   encodings can be recognised by tag.

   It holds no state and reads only the tables ({!Table}), so every stage
   from extraction to the printer can ask it; the environment-aware
   questions built on these live in {!Core_to_cpp.Types}. *)

(** {2 Asking whether a type is erased}

    Several predicates here answer some version of "is this [std::any]", and
    picking the wrong one silently yields [false] rather than an error.  They
    sit at three layers, and the layer is the thing to choose by:

    - {b Structural} (this module, and {!Cpp_ir.Types}):
      [Cpp_ir.Types.prints_as_any], [Cpp_ir.Types.is_box],
      {!is_cpp_dummy_type}, {!has_tany_in_type}, {!has_erased_type_in_type}.
      These look only at the type node in front of them.  They cannot see
      through a [using] alias, so a caller holding a type that {e might} be
      an alias must run [Core_to_cpp.Types.unfold_cpp_typedef] first.  Note
      also that a [Core.Type.Erased] converts to a CppIR [Erased] marker, not
      to [Any]: {!has_tany_in_type} misses it and {!has_erased_type_in_type}
      does not.
    - {b Environment-aware}: [Core_to_cpp.Types.resolves_to_any_type], and
      [Core_to_cpp.Erasure]'s [spells_as_any], [is_boxed_source] and above
      all [classify_erasure],
      which is the one to reach for when the question is whether a {e value}
      may be boxed or cast.  These follow the Core type table and the typedef
      chain.
    - {b Printer} ({!Cpp_passes.Erasure}): [is_any_shaped], which consults the
      alias set accumulated while emitting declarations, and so is only
      meaningful during printing. *)

(** [instance_type_args args] -- a typeclass's type arguments as both the
    instance's signature and its call sites must spell them.  A type argument
    extraction erased to [Core.Type.Erased] becomes [Core.Type.Unknown]: the parameter standing
    at it keeps its slot, at the erased type the concept also spells it. *)
val instance_type_args : 'p Core.Type.at list -> 'p Core.Type.at list

(** {2 Constructor name resolution} *)

(** Struct name for the C++ representation of a constructor global reference. *)
val ctor_struct_name_of_ref : ?fallback_idx:int -> Names.GlobRef.t -> string

(** Struct identifier for the C++ representation of a constructor global reference. *)
val ctor_struct_id_of_ref :
  ?fallback_idx:int -> Names.GlobRef.t -> Names.variable

(** {2 Type resolution and variable maps} *)

(** Resolve a Core type through any metavariable indirection. *)
val resolve_meta : 'p Core.Type.at -> 'p Core.Type.at

(** Unfold a type alias whose body is a function type, substituting the
    alias's own type arguments; any other type is returned unchanged. *)
val expand_core_fun_alias : 'p Core.Type.at -> 'p Core.Type.at

(** Whether a Core type is a function type, spelled out or through an alias
    of one ([consumer := list nat -> nat -> nat]). *)
val is_function_type : 'p Core.Type.at -> bool

(** [function_result n ty]: what a declaration of type [ty] binding [n]
    parameters returns, where that is a function type ({!is_function_type}):
    the Core type a lambda its body returns is written against, by lowering
    and by {!Core_plan.Elaborate} alike. *)
val function_result : int -> 'p Core.Type.at -> 'p Core.Type.at option

(** Build the substitution mapping type variables of one C++ type to the
    corresponding sub-types of another. *)
val extract_tvar_map :
  Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t -> (Names.variable * Cpp_ir.Lowered.Type.t) list

(** Find the arguments of a self- or mutually-recursive occurrence in a type. *)
val find_self_ref_args :
  is_self_or_mutual:(Names.GlobRef.t -> bool) ->
  'p Core.Type.at -> 'p Core.Type.at list option

(** {2 Erasure classification} *)

(** Whether a Core type is erased at its root (not looking inside it): an
    unresolved [Core.Type.Meta], a [Core.Type.Open] hole, a [Core.Type.Erased], or a schematic [Core.Type.Variable]. *)
val is_erased_core_type : 'p Core.Type.at -> bool

(** Whether a Core type contains an erased component anywhere within it.
    Arrows are opaque unless [~in_arrows:true]. *)
val core_type_contains_erased : ?in_arrows:bool -> 'p Core.Type.at -> bool

(** Whether a type variable survives anywhere in a Core type: a variable no
    substitution reached, which would be spelled as an out-of-scope template
    parameter. *)
val core_type_contains_tvar : 'p Core.Type.at -> bool

(** {2 Arrow and codomain analysis} *)

(** The codomain (final result type) of a Core arrow type. *)
val core_codomain : 'p Core.Type.at -> 'p Core.Type.at

(** The registered monad ({!Table.is_monad}) a computation of this type runs
    in: its codomain's head, seen through type aliases -- [stateT S (itree E)
    T] is [S -> itree E (S * T)], a computation in [itree]. *)
val codomain_monad : 'p Core.Type.at -> Names.GlobRef.t option

(** The registered monad heading the type itself, seen through aliases --
    [CFGtop A] for [itree CFGEtop A] -- or [None] for one that is not a
    computation (a function type among them, however it is spelled).
    {!is_monadic_core_type} reads the spelling alone. *)
val type_monad : 'p Core.Type.at -> Names.GlobRef.t option

(** The domains of a Core arrow type, in argument order -- every arrow,
    erased ones included, so a position in the result is a position in the
    type. Only the arrow spine is chased through metavariables. *)
val core_domains : 'p Core.Type.at -> 'p Core.Type.at list

(** Why a binder -- a lambda's, a fixpoint's, a declaration's domain -- is
    not a parameter at run time: extraction erased it, its type being a type
    ([Type_binder]), a proof ([Proof]) or an argument declared implicit
    ([Implicit], from [Crane Extraction Implicit]), so every argument list
    drops it; or its type is [void] ([Void]) or a class holding only types
    ([Content_free], {!content_free_class}), so it takes no C++ parameter. *)
type erasure =
  | Type_binder
  | Proof
  | Implicit of Names.GlobRef.t * int
  | Void
  | Content_free

(** What a binder is at run time.  Every site asking whether a binder is a
    run-time parameter reads {!binder_role}, or one of the predicates below
    built on it, never the binder's type directly. *)
type binder_role =
  | Runtime
  | Erased of erasure

(** The role of a binder of the type. *)
val binder_role : 'p Core.Type.at -> binder_role

(** The erasure extraction recorded in a binder's type ([Type_binder],
    [Proof] or [Implicit]), if it did. *)
val extraction_erasure : 'p Core.Type.at -> erasure option

(** Whether extraction erased a binder of the type: no call passes an
    argument for it.  A [void] binder is not one -- see {!binder_role}. *)
val erased_by_extraction : 'p Core.Type.at -> bool

(** The domains of a Core arrow type, in argument order, with the ones
    extraction erased dropped -- one entry per argument a C++ call passes. *)
val core_value_domains : 'p Core.Type.at -> 'p Core.Type.at list

(** A definition's parameters as its function takes them: the leading
    lambdas of [b], innermost first, as many as its type [ty] has domains.
    Extraction may uncurry a body whose codomain is an alias for a function
    type ([State S A]); the lambdas past the type's arrows stay in the body,
    as the closure it returns. *)
val collect_typed_lams :
  'p Core.Type.at -> 'p Core.Expr.at -> (Core.Binder_name.t * 'p Core.Type.at) list * 'p Core.Expr.at

(** [eta_parameters ty params]: the parameters, innermost first, a function
    of type [ty] whose leading lambdas bind [params] ({!collect_typed_lams})
    is given past them -- an [x] at each domain the lambdas stop short of,
    told apart when lowering names them. *)
val eta_parameters :
  'p Core.Type.at -> (Core.Binder_name.t * 'p Core.Type.at) list -> (Core.Binder_name.t * 'p Core.Type.at) list

(** [unwritten_parameters ty params body]: the {!eta_parameters} of a
    definition whose leading lambdas bind [params] over [body].  In a
    normalized program ({!Core_plan.Normal_form}) every definition binds every
    parameter its type declares, so these are the parameters of an axiom or
    an exception, which has no body to bind them; under [CRANE_CHECK_IR] any
    other definition missing one is a violation. *)
val unwritten_parameters :
  'p Core.Type.at ->
  (Core.Binder_name.t * 'p Core.Type.at) list ->
  'p Core.Expr.at ->
  (Core.Binder_name.t * 'p Core.Type.at) list

(** The parameters a function of type [ty] defined by [b] is generated with,
    innermost first -- its {!unwritten_parameters}, then the lambdas
    {!collect_typed_lams} finds -- and the body under them. *)
val declared_parameters :
  'p Core.Type.at -> 'p Core.Expr.at -> (Core.Binder_name.t * 'p Core.Type.at) list * 'p Core.Expr.at

(** [eta_expand_to ty b] gives [b] as many binders as [ty] has value arrows,
    added innermost so the lambdas already written keep their names. A body
    that stops short of its type is a partial application, which no C++ slot of
    a known signature can hold. *)
val eta_expand_to : 'p Core.Type.at -> 'p Core.Expr.at -> 'p Core.Expr.at

(** A class method's type with the leading domains a concept erased -- its own
    [forall A] binders and the class instance -- stripped back off, as read
    from the projection constant which kept them. *)
val strip_erased_method_prefix : 'p Core.Type.at -> 'p Core.Type.at

(** How many of the class's parameters the projection [proj] takes in front
    of its dictionary, erased; [0] when its type is not known. *)
val projection_class_arity : Names.GlobRef.t -> int

(** The arguments a higher-kinded carrier has already fixed: [Fn (prod X)]
    fixes the pair's first component, while the eta-expanded [option _] fixes
    nothing.  What is left is what the class still applies. *)
val hkt_carrier_fixed_args : int -> 'p Core.Type.at -> 'p Core.Type.at list

(** [recover_method_quantifier class_ref field_ref erased] is the type of a
    class field with its own [forall A] intact -- the projection constant's
    type with the class's erased prefix stripped -- or [erased] when the
    projection's type is not known. *)
val recover_method_quantifier : Names.GlobRef.t -> Names.GlobRef.t -> Core.Type.t -> Core.Type.t

(** Whether an instance declares class field [field_ref] of [class_ref] as a
    member template: where {!recover_method_quantifier} takes the quantifier
    back.  Its arguments and result are then the method's own, not erased. *)
val method_is_member_template : Names.GlobRef.t -> Names.GlobRef.t -> bool

(** [method_tvar_count class_ref ty] is the arity of the member template an
    instance method of type [ty] emits: the type variables the method
    quantifies on its own, past the class's parameters.  The instance, the
    concept's requirement and a call agree on it by reading it here. *)
val method_tvar_count : Names.GlobRef.t -> 'p Core.Type.at -> int

(** [core_drop_arrows n t] is what is left of [t] once [n] of its value-carrying
    arrows have been applied; [Core.Type.Unknown] if it has fewer than [n]. *)
val core_drop_arrows : int -> 'p Core.Type.at -> 'p Core.Type.at

(** Count the number of value-carrying arrows in a Core type. *)
val count_core_value_arrows : 'p Core.Type.at -> int

(** Whether the codomain of a Core type is a type variable. *)
val core_codomain_is_tvar : 'p Core.Type.at -> bool

(** Count the total number of arrows in a Core type. *)
val count_core_arrows : 'p Core.Type.at -> int

(** Whether a Core type is monadic. *)
val is_monadic_core_type : 'p Core.Type.at -> bool

(** {2 Unit and void classification} *)

(** Whether a Core type is void. *)
val core_type_is_void : 'p Core.Type.at -> bool

(** Whether a binder of the type is a parameter at run time: its
    {!binder_role} is [Runtime]. *)
val is_runtime_binder_type : 'p Core.Type.at -> bool

(** Whether [r] is a type class whose one instance holds only types, the
    [ST.Refs] or [STM.TVars] a program is polymorphic in: no lambda,
    function type or call writes a value of it.  [unit] is not one. *)
val content_free_class : Names.GlobRef.t -> bool

(** Whether a Core type is a {!content_free_class}. *)
val core_type_is_content_free_class : 'p Core.Type.at -> bool

(** Whether a binder of the type is erased for being [void] or a
    {!content_free_class} ([Erased Void], [Erased Content_free]): an
    argument list in Core keeps it; no C++ signature, function type or call
    writes it. *)
val unwritten_binder : 'p Core.Type.at -> bool

(** {2 [unit]}

    [unit] is written nowhere Crane decides how a value travels, and as
    [std::monostate] wherever a type variable could stand
    ([docs/Design-Principles.md], principle 7):

    - what a definition or a class's method answers: [void]
      ({!Core_to_cpp.Monadic.global_is_void});
    - what it takes: no parameter ({!declaration_drops_binder}), the
      instance's method adapted to a class whose method keeps one;
    - a constructor's or record's field declared [unit]: no field, its reads
      [tt] ({!Rocq_to_core.Extraction}, {!Table.unit_fields_of});
    - an action held as a value: [crane::fn<A()>]
      ({!core_type_is_suspended});
    - a type argument, and what a function {e value} takes or answers:
      [std::monostate], since the holder may be generic in it.

    The declared type decides, not the instantiated one: a field of type [A]
    at [A := unit] is a [std::monostate].  Where the two sides meet, a value
    is built from the [void] call ({!Core_to_cpp.Monadic.wrap_void_call_as_value})
    or dropped, and {!Cpp_passes.Unread_answers} drops an answer nothing
    reads. *)

(** Whether [ty] is what performing a suspended action passes it. *)
val core_type_is_suspension : 'p Core.Type.at -> bool

(** Whether [ty] is a suspended action
    ({!Core_passes.Suspended_actions}): a function of its own, called with
    nothing, that no other arrow of a type is grouped with. *)
val core_type_is_suspended : 'p Core.Type.at -> bool

(** Where the arguments of a call end by performing the action the call with
    those before answers, those before: performing it is a call of its own,
    of what the first answers. *)
val performed_answer : Core.Expr.t list -> Core.Expr.t list option

(** Whether a Core type is unit. *)
val core_type_is_unit : 'p Core.Type.at -> bool

(** Whether a function declaration's parameter of the type is left out of its
    C++ signature: an unwritten one ({!unwritten_binder}), a [unit] one, or
    one of a content-free singleton.  A callable
    value's parameter is kept. *)
val declaration_drops_binder : Core.Type.t -> bool

(** [declaration_drops_parameter decl_ty i binder_ty]: whether the declaration
    of type [decl_ty] leaves out its [i]th parameter (0-based, source order),
    read off the declared domain; [binder_ty] answers past the declared
    arrows. *)
val declaration_drops_parameter : Core.Type.t -> int -> Core.Type.t -> bool

(** Whether [r] projects a field holding a value, a record's: a class's
    projection is its method, a definition of each instance, declared as
    definitions are. *)
val projects_stored_field : Names.GlobRef.t -> bool

(** [own_type_variables ~n_outer tys] -- whether a local definition whose
    types are [tys], lowered under a head of [n_outer] type variables, has a
    variable of its own: one past the head's.  Such a definition is lifted
    to a function template, or inlined, rather than bound to a local. *)
val own_type_variables : n_outer:int -> 'p Core.Type.at list -> bool

(** Whether a C++ type is the unit type. *)
val is_cpp_unit_type : Cpp_ir.Lowered.Type.t -> bool

(** Whether a Core type is unit or void. *)
val core_type_is_unit_or_void : 'p Core.Type.at -> bool

(** {2 Value-type filtering} *)

(** Keep only the value-carrying types from a list of Core types. *)
val filter_value_types : 'p Core.Type.at list -> 'p Core.Type.at list

(** [core_codomain_erases_to_any n ty]: whether [ty]'s codomain, past [n]
    value arrows, erases to [std::any] -- a type variable reached after a
    [Core.Type.Erased Core.Erasure_reason.Type_argument] domain, the mark of a higher-rank quantified function.
    [has_dummy] is the accumulator; callers omit it. *)
val core_codomain_erases_to_any :
  ?has_dummy:bool -> int -> 'p Core.Type.at -> bool

(** What a Core type returns once [n] value arguments have been applied,
    skipping erased domains.  [None] where it has fewer value arrows. *)
val core_codomain_after : int -> 'p Core.Type.at -> 'p Core.Type.at option

(** {2 Type variables in C++ types} *)

(** Whether a C++ type contains a type variable. *)
val contains_tvar : Cpp_ir.Lowered.Type.t -> bool

(** {2 Well-known global references} *)

(** Whether a global reference is the standard library's [prod], by
    identity. *)
val is_prod_global : Names.GlobRef.t -> bool

(** Structural equality of two C++ types, seen through [Const] and
    [In_namespace] and comparing indexed type variables by index alone. *)
val cpp_ty_eq : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t -> bool

(** Whether a global reference is the standard library's [list], by
    identity. *)
val is_list_global : Names.GlobRef.t -> bool

(** Whether [g] is [list] under a custom mapping, so that its values are a C++
    container rather than a Crane inductive. *)
val is_custom_list_global : Names.GlobRef.t -> bool

(** Struct names for the two [list] constructors (cons and nil). *)
val list_ctor_struct_names : Names.GlobRef.t -> string * string

(** {2 Dummy and erased C++ types} *)

(** Whether a C++ type is an [Erased] marker (a type, proof or implicit
    position erasure removed). *)
val is_cpp_dummy_type : Cpp_ir.Lowered.Type.t -> bool

(** The type under any module or namespace qualification.  Questions about
    what a type {i is} -- which inductive, at which instantiation -- are about
    the type inside the qualification, not the wrapper. *)
val unqualify_ty : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** How a value is represented in the slot it is built into: [Native], at its
    own type, or [Boxed] inside a [std::any] at the canonical erased shape,
    whose depth the {!box_kind} says.  Decided once per slot
    ({!Core_to_cpp.Types.slot_repr_of_cpp_type}) and carried in the slot. *)
type slot_repr = Native | Boxed of box_kind

(** What a boxed slot stands for: [Var_box], a type variable (an erased field,
    an existential's payload), read at whatever type its consumer knows;
    [Family_box], a value-indexed family ([den t]), whose generic consumers
    read every level boxed, a list's elements included. *)
and box_kind = Var_box | Family_box

(** [names_erased_alias t] -- [t] names a type-level declaration whose body
    erased, spelled through its alias [using X = std::any]. *)
val names_erased_alias : Cpp_ir.Lowered.Type.t -> bool

(** True of a function type whose whole signature erased to [std::any].
    Stricter than a function type whose domain alone erased. *)
val is_fully_erased_fun_ty : Cpp_ir.Lowered.Type.t -> bool

(** True of a function type that erased its arguments but kept a concrete
    result, so a closure reaching it needs the [crane_erase_fn] adapter. *)
val partially_erased_fun_ty : Cpp_ir.Lowered.Type.t -> bool

(** True of a function type that erased at least one argument, whichever way its
    result went: the condition under which a closure needs the [crane_erase_fn]
    adapter to reach the slot.  Strictly weaker than
    {!partially_erased_fun_ty}, and independent of {!is_fully_erased_fun_ty}. *)
val erased_domain_fun_ty : Cpp_ir.Lowered.Type.t -> bool



(** Replace every opaque type ({!Representation_obligation.Opaque_type}) in a
    type with [Any].  Apply at
    any position where the type is written down (field, parameter, return type,
    template argument): spelling [std::any] in a declaration is what makes the
    value boxed, so no opaque type may survive into the generated header. *)
val materialise_opaque : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** Whether every component of a C++ type is erased. *)
val is_all_erased : Cpp_ir.Lowered.Type.t -> bool

(** The template arguments of a C++ type. *)
val extract_template_args : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t list

(** Whether a Core type stands at an erased position, [std::any] in C++: a
    type variable, [Core.Type.Unknown], an unresolved [Core.Type.Meta] or a [Core.Type.Open] hole.
    Unlike {!is_erased_core_type} it counts every [Core.Type.Variable] and not [Core.Type.Erased]. *)
val is_core_erased_ty : 'p Core.Type.at -> bool

(** An [Entity] for the global [r] at [tys], with its inline template
    ({!Table.inline_template}); [yields] is the type it evaluates to, the only
    record of it for a [%result] block template in value position. *)
val global_entity : ?yields:Cpp_ir.Lowered.Type.t -> Names.GlobRef.t -> Cpp_ir.Lowered.Type.t list -> Cpp_ir.Lowered.Expr.t

(** {2 Skipped types} *)

(** Whether a C++ type should be skipped during extraction. *)
val is_skipped_cpp_type : Cpp_ir.Lowered.Type.t -> bool

(** Whether a C++ type is a type class's, under [const], a reference or a
    [shared_ptr]. *)
val is_typeclass_type_cpp : Cpp_ir.Lowered.Type.t -> bool

(** Whether a Core type should be skipped during extraction. *)
val is_skipped_core_type : 'p Core.Type.at -> bool

(** {2 [any] and erasure detection} *)

(** Whether a C++ type contains an erased type anywhere within it. *)
val has_erased_type_in_type : Cpp_ir.Lowered.Type.t -> bool

(** {2 Type-variable presence, substitution, and erasure} *)

(** Whether a Core type contains a type variable. *)
val has_tvar : 'p Core.Type.at -> bool

(** Map a transformation over all Core types embedded in an AST. *)
val map_types_in_ast :
  ('p Core.Type.at -> 'p Core.Type.at) -> 'p Core.Expr.at -> 'p Core.Expr.at

(** Substitute type variables (by index) within a Core type. *)
val subst_tvars_type :
  (int * 'p Core.Type.at) list -> 'p Core.Type.at -> 'p Core.Type.at

(** {2 Quantified variables}

    A {!Core.Type.Forall} binds [Bound 1] in its body. *)

(** [map_bound f t] is [t] with [f k i] in place of each [Bound i], [k] the
    number of quantifiers of [t] the occurrence is under: the one traversal
    every de Bruijn operation on quantified variables is. *)
val map_bound : (int -> int -> 'p Core.Type.at) -> 'p Core.Type.at -> 'p Core.Type.at

(** [shift_bound d t] is [t] with each quantified variable free in it moved
    [d] binders further out. *)
val shift_bound : int -> 'p Core.Type.at -> 'p Core.Type.at

(** [substitute_bound u body] is the quantifier body [body] with [u] for the
    variable the quantifier binds, the variables bound further out moved one
    binder in. *)
val substitute_bound : 'p Core.Type.at -> 'p Core.Type.at -> 'p Core.Type.at

(** [open_forall u t] is the body of the quantifier [t] instantiated at [u],
    or [None] when [t] is no quantifier. *)
val open_forall : 'p Core.Type.at -> 'p Core.Type.at -> 'p Core.Type.at option

(** The body of a type abstraction over [q] ({!Core.Expr.Type_lambda}) as
    its term body reads it: [q]'s body at the abstraction's variable,
    [Skolem q.binder]. *)
val open_type_lambda : 'p Core.Quantifier.t -> 'p Core.Type.at

(** The greatest de Bruijn index of a quantified variable free in a type
    ([Bound i] under fewer than [i] of its quantifiers), as binders out from
    its top; [0] when none is. *)
val free_bound : 'p Core.Type.at -> int

(** [boxed_view q] is what the boxed quantifier [Boxed_quantifier q] stands
    for: the arrow from the erased slot a type argument takes to [q]'s body
    at the box, [Unknown]. *)
val boxed_view : 'p Core.Quantifier.t -> 'p Core.Type.at

(** Erase type variables within a C++ type. *)
val tvar_erase_type : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** Erase a type down to its outermost applied type constructors, boxing every
    leaf: [List<Nat>] becomes [List<std::any>], [Nat] becomes [std::any]. *)
val index_erase_type : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** {!index_erase_type} of a type argument of an applied constructor: a flat
    inductive argument is a leaf, boxed whole. *)
val index_erase_type_argument : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** Whether a C++ type is erased. *)
val type_is_erased : Cpp_ir.Lowered.Type.t -> bool

(** {2 Function argument and return decomposition} *)

(** The final return type of a Core type. *)
val core_return_type : 'p Core.Type.at -> 'p Core.Type.at

(** Whether a global has no C++ name to be written as: it is mapped to the
    empty string ({!Table.has_no_spelling}), or, unmapped, it lives in a module
    [Crane Extract Skip Module] left out, so its would-be name is introduced
    nowhere. *)
val ref_has_no_cpp_name : Names.GlobRef.t -> bool

(** Whether a C++ type, as the printer will write it, mentions a global with
    no C++ name ({!ref_has_no_cpp_name}).  An application of a nameless
    constructor prints as its argument, so that constructor alone does not
    count.  Asked before writing a type into a position that has an
    alternative to writing it. *)
val has_no_cpp_spelling : Cpp_ir.Lowered.Type.t -> bool

(** Whether a Core type's result is a skipped type, such as a [ReSum]
    instance. *)
val core_ret_is_skipped : 'p Core.Type.at -> bool

(** Whether a value of this Core type is a typeclass instance -- kept or
    skipped.  An instance parameterised over types is still one, so the
    question is put to the result. *)
val core_type_is_instance : 'p Core.Type.at -> bool

(** Split a Core type into its argument types and return type, given the
    already-known leading argument types. *)
val get_args_and_ret :
  'p Core.Type.at list ->
  'p Core.Type.at -> 'p Core.Type.at list * 'p Core.Type.at

(** Strip [n] leading arrows from a Core type, if possible. *)
val strip_arrows_n : int -> 'p Core.Type.at -> 'p Core.Type.at option

(** {!strip_arrows_n}, reading a function alias the arrows run into as the
    arrows it abbreviates: [st nat] applied once more, [st A := nat -> A *
    nat], is [nat * nat]. *)
val strip_arrows_through_aliases : int -> 'p Core.Type.at -> 'p Core.Type.at option

(** Strip reference and const qualifiers from a C++ type. *)
val strip_cpp_ref_const : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** Count the real (non-erased) arguments among a list of Core AST nodes. *)
val count_real_core_args : 'p Core.Expr.at list -> int

(** {2 Value-type and copyability classification} *)

(** Under [Crane BoxedFields], whether a constructor field declared at Core
    type [ty] is stored behind the recursive-field smart pointer: an
    inductive, custom-mapped or not, that is not coinductive (its value is a
    lazy cell already) and whose copy is not free.  A field typed by a
    parameter is not: its type is not known where the field is declared. *)
val boxes_field : 'p Core.Type.at -> bool

(** Under [Crane BoxedFields], whether a constructor field of inductive
    [owner] declared at Core type [ty] is one of the inductive's type
    parameters, stored as [crane::field<T>]: boxed or not per instantiation,
    by what copying the instantiating type costs.  Not in a shared variant:
    its alternative is a block already, shared rather than copied, and a box
    inside it would be a second allocation sharing nothing more. *)
val boxes_param_field : owner:Names.GlobRef.t -> 'p Core.Type.at -> bool

(** How a constructor stores its fields, as its declaration types them.  A
    pattern on the constructor binds its non-erased fields, numbered from 0. *)
module Ctor_fields : sig
  (** A constructor's inductive and its non-erased field types. *)
  type t = private {
    inductive : Names.GlobRef.t;  (** the constructor's inductive *)
    types : Core.Type.t list;  (** the non-erased fields, in order *)
  }

  (** The fields of a constructor, as its declaration records them; no
      fields when the declaration is not known. *)
  val of_ctor : Names.GlobRef.t -> t

  (** The inductive itself, or one of its mutual siblings. *)
  val is_self_or_mutual : t -> Names.GlobRef.t -> bool

  (** Field [i] is typed by the inductive or a sibling. *)
  val self_or_mutual_ref : t -> int -> bool

  (** Field [i] is another type applied to one mentioning the inductive. *)
  val nested_self_ref : t -> int -> bool

  (** Field [i] reaches the inductive through a container whose elements are
      boxed, which breaks the completeness cycle: it is stored by value. *)
  val recurses_through_boxed : t -> int -> bool

  (** Under [Crane BoxedFields], field [i] is boxed for its own type
      ({!boxes_field}) or for being typed by a parameter
      ({!boxes_param_field}). *)
  val boxed : t -> int -> bool

  (** Under [Crane BoxedFields], field [i] is typed by one of the inductive's
      parameters and stored as [crane::field<T>] ({!boxes_param_field}). *)
  val param_boxed : t -> int -> bool

  (** Field [i] is held behind a pointer, so a pattern binds the pointer
      rather than the value: a recursive field (one not stored by value
      through a boxed container), or a {!boxed} or {!param_boxed} one; never
      in a coinductive. *)
  val behind_pointer : t -> int -> bool
end

(** Whether a C++ type is trivially copyable: an enum, or a mapped type
    whose copy model says so at its arguments. *)
val is_trivially_copyable_type : Cpp_ir.Lowered.Type.t -> bool

(** {!is_trivially_copyable_type} read off a Core type. *)
val core_is_trivially_copyable : Core.Type.t -> bool

(** Whether a Core type is a product type. *)
val is_prod_core_type : 'p Core.Type.at -> bool


(** {2 Well-known Coq constructor tag indices} *)

(** 1-based constructor index of [xI] (the [2n+1] case) in Rocq's
    [BinNums.positive]. *)
val positive_xI_idx : int

(** 1-based constructor index of [xO] (the [2n] case) in Rocq's
    [BinNums.positive]. *)
val positive_xO_idx : int

(** 1-based constructor index of [xH] (the [1] case) in Rocq's
    [BinNums.positive]. *)
val positive_xH_idx : int

(** 1-based constructor index of [Zpos] in Rocq's [BinNums.Z]
    (constructors [Z0], [Zpos], [Zneg]). *)
val z_pos_idx : int

(** 1-based constructor index of [Zneg] in Rocq's [BinNums.Z]. *)
val z_neg_idx : int

(** 1-based constructor index of [Nil] in Rocq's [Decimal.uint] and
    [Hexadecimal.uint]. *)
val uint_nil_idx : int

(** 1-based constructor index of [D0] in Rocq's [Decimal.uint]; the digit
    constructors [D0]..[D9] occupy the contiguous range
    [decimal_d0_idx]..[decimal_d9_idx]. *)
val decimal_d0_idx : int

(** 1-based constructor index of [D9], the last digit constructor of Rocq's
    [Decimal.uint]. *)
val decimal_d9_idx : int

(** 1-based constructor index of [D0] in Rocq's [Hexadecimal.uint]; the digit
    constructors [D0]..[Df] occupy the contiguous range
    [hex_d0_idx]..[hex_df_idx]. *)
val hex_d0_idx : int

(** 1-based constructor index of [Df], the last digit constructor of Rocq's
    [Hexadecimal.uint]. *)
val hex_df_idx : int

(** 1-based constructor index of [UIntDecimal] in Rocq's [Number.uint]. *)
val num_uint_decimal_idx : int

(** 1-based constructor index of [UIntHexadecimal] in Rocq's [Number.uint]. *)
val num_uint_hex_idx : int

(** 1-based constructor index of [Pos] in Rocq's [Decimal.signed_int] /
    [Hexadecimal.signed_int]. *)
val signed_pos_idx : int

(** 1-based constructor index of [Neg] in Rocq's [Decimal.signed_int] /
    [Hexadecimal.signed_int]. *)
val signed_neg_idx : int

(** {2 Template-parameter shape of a C++ signature} *)

(** Set of type-variable indices. *)
module IntSet : module type of Core_util.IntSet

(** The 0-based type-argument positions a custom template string writes:
    its [%t{i}] and [%elem{i}] holes. *)
val template_referenced_positions : string -> IntSet.t

(** The type-argument positions a custom/monad global's template string
    mentions, or [None] when it has no template (all positions count). *)
val custom_referenced_positions_opt : Names.GlobRef.t -> IntSet.t option

(** Whether a spelling of [g] writes its type argument at a position; the
    predicate {!written_type_args} filters by. *)
val type_arg_is_written : Names.GlobRef.t -> int -> bool

(** [Some k] where the custom template of the type [g] is its [k]th type
    argument and nothing else ([%t1], an erased [itree E R]): a value of
    [g] at some arguments is a value of that argument. *)
val spelled_as_argument : Names.GlobRef.t -> int option

(** Replace every unwritten type argument (see {!written_type_args}) by
    [void], so a predicate over the result reads the type as it is spelled. *)
val prune_unwritten_args : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** Whether a single type node erases to [std::any]. *)
val is_tany_node : Cpp_ir.Lowered.Type.t -> bool

(** Whether a C++ type contains [any] anywhere within it. *)
val has_tany_in_type : Cpp_ir.Lowered.Type.t -> bool

(** Like {!has_tany_in_type}, but asking of the type as it is {e spelled}: an
    erased argument in a position nothing writes never reaches the C++. *)
val has_tany_written : Cpp_ir.Lowered.Type.t -> bool

(** Whether a C++ type contains an unnamed type variable. *)
val has_unnamed_tvar : Cpp_ir.Lowered.Type.t -> bool

(** [resolve_tvars_to_any ty] replaces every unresolved type variable in [ty]
    with [Any], so an [any_cast] target has a C++ spelling. *)
val resolve_tvars_to_any : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** {!filter_erased_type_args} over arguments each carrying a key -- the
    scheme variable it stands for -- which survives with it. *)
val filter_erased_keyed :
  ?preserve_positions:bool -> ('k * Cpp_ir.Lowered.Type.t) list -> ('k * Cpp_ir.Lowered.Type.t) list

(** Filter erased type arguments out of a C++ type-argument list, optionally
    preserving positions. *)
val filter_erased_type_args : ?preserve_positions:bool -> Cpp_ir.Lowered.Type.t list -> Cpp_ir.Lowered.Type.t list

(** [refine_erased_by ~expected actual] takes, at every position where
    [actual] erased and [expected] did not, the spelling [expected] gives: the
    slot has already written the type down, and that is what every producer for
    it has to agree on.  A position where both are concrete keeps [actual]'s
    spelling, and a shape mismatch is left alone. *)
val refine_erased_by : expected:Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** [refine_erased ~writable have want] is [have] with each of its erased
    nodes replaced by whatever [want] states in the same position, at any
    depth.

    Erased nodes only, and that is the whole discipline: the position may fill
    what the term left open and may never respell what it stated.  Structure
    has to match before the descent continues -- a different head, or a
    different arity, means the two are not talking about the same position and
    [have] stands.

    A [Core.Type.Open] is the hole extraction left, and the term shares it with every
    other mention of the same unknown -- the annotation on a match over the
    value as well as the value's own type.  It is immutable: each hole
    filled is added to [fills],
    with what it was filled with, so that the caller can carry the answer to
    the terms that mention it ({!fill_holes}), and [have] is read through
    the holes already there, so a hole met twice is filled once.

    [writable] decides whether a type [want] offers can be written where
    [have] is going.  A type variable belonging to another scope is not, however
    concrete [want] looks; the caller supplies that judgement because only it
    knows which names its scope declares. *)
val refine_erased :
  ?fills:(Core.Open.t * 'p Core.Type.at) list ref ->
  writable:('p Core.Type.at -> bool) ->
  'p Core.Type.at ->
  'p Core.Type.at ->
  'p Core.Type.at

(** [fill_holes_type fills t] is [t] with each hole of [fills] standing as
    the type it is paired with; [t] itself where it mentions none of them. *)
val fill_holes_type : (Core.Open.t * 'p Core.Type.at) list -> 'p Core.Type.at -> 'p Core.Type.at

(** {!fill_holes_type} in every annotation of a term. *)
val fill_holes : (Core.Open.t * 'p Core.Type.at) list -> 'p Core.Expr.at -> 'p Core.Expr.at

(** [refine_param_from_slot ~tvars ~slot bare] spells a parameter from the
    slot it flows into rather than from its own uninferred type.  Type
    variables [slot] borrows from the callee's declaration -- the ones neither
    [tvars] nor [bare] can name -- are the ones the caller's erasure already
    dropped, which is why the parameter has nothing better to say; they become
    [std::any] and the rest of the slot's spelling stands.

    [bare] counts as a scope of its own, and not as a convenience.  A name the
    parameter's own type already spells is nameable here by construction,
    whatever [tvars] says -- and [tvars] holds the enclosing declaration's
    quantifiers, so it does not hold one the {e lambda} invents.  A rank-2
    carrier arrives exactly so: [bare = MemM<T2>] with [T2] bound by the lambda
    itself.  Erasing it spells [MemM<std::any>] and takes the template head
    with it, and the same happens to the codomain
    ([stateT<st, itree_tc, T2>]), which is how the two halves of one lambda
    come apart.

    A name [bare] already spells, it also keeps.  The slot is the callee's
    declaration with this call's arguments substituted in, and a substitution
    that does not describe this call resolves a name to something else
    entirely -- [void], at one site.  Erasing a name the parameter cannot spell
    is the whole point; replacing one it can is a different operation, so the
    result must still mention every name [bare] mentions.

    And the slot must {e say} something, which it may fail to do while still
    differing structurally.  Two differences that say nothing: which spelling
    of erasure it uses ([Any] node or [Erased] marker), and what de Bruijn
    index it gives a type variable -- the slot's indices are the callee's, so
    they are not the caller's to adopt even where the name agrees.  The
    comparison normalises both away, and an unchanged slot is no slot at all.

    Erasure bounds it at both ends, and [bare] is returned unchanged outside
    them.  A parameter whose own type erases nowhere has nothing to gain and a
    name to lose -- the slot would spell its [T1] as [std::any].  And the
    result must erase somewhere too: the body was generated against the erased
    view and unboxes at it, so a slot that erases nowhere is one the body's
    [std::any_cast]s no longer agree with.

    Both ends ask {!has_erased_type_in_type}, which is the widest of the three
    erasure predicates and deliberately so.  The question is whether the type
    {e is} erased, not whether the erasure is visible in the spelling
    ({!has_tany_written} says no for [std::optional<std::any>], which writes no
    type argument) nor whether it has reached [std::any] yet
    ({!has_tany_in_type} says no while the position still holds an
    [Erased] marker). *)
val refine_param_from_slot :
  tvars:Names.Id.t list -> slot:Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** [(index, name)] of every type variable in a C++ type, sorted by index. *)
val get_tvars_indexed : Cpp_ir.Lowered.Type.t -> (int * Names.Id.t) list

(** The type variables a C++ type spells, with their indices:
    {!get_tvars_indexed} of the type with the arguments a custom template
    does not name pruned.  A variable the Core type has and C++ spells
    nowhere -- the event family of an erased [itree E A], written [%t1] --
    is not among them. *)
val spelled_tvars_indexed : Cpp_ir.Lowered.Type.t -> (int * Names.Id.t) list

(** The names of the type variables in a C++ type, sorted by index. *)
val get_tvars : Cpp_ir.Lowered.Type.t -> Names.Id.t list

(** The indices of the type variables in a C++ type, sorted. *)
val get_tvar_indices : Cpp_ir.Lowered.Type.t -> int list

(** The arity at which the rendered type applies each type variable, keyed
    by index, skipping the positions a spelling does not write
    ({!written_type_args}).  Erasure can leave an application in the Core type
    that the C++ type never spells, so where a rendered type is available its
    arities are the ones its users must agree with. *)
val rendered_tvar_arities : Cpp_ir.Lowered.Type.t -> (int, int) Hashtbl.t

(** The type-variable indices a C++ type actually renders, skipping the
    positions a spelling does not write ({!written_type_args}): a phantom
    there, such as the [E] of [itree E R], is one C++ cannot deduce.
    Unsorted. *)
val get_rendered_tvar_indices : Cpp_ir.Lowered.Type.t -> int list

(** [primary_tvar_indices dom cod] is the set of type-variable indices
    represented concretely in a generated signature, and so deducible from a
    call. The rest are phantom: a caller must spell them out. *)
val primary_tvar_indices : Cpp_ir.Lowered.Type.t list -> Cpp_ir.Lowered.Type.t -> IntSet.t

(** The type-variable indices appearing in type INDEX positions of inductives
    in a Core type, and inside a quantifier ({!Core.Type.Forall}).
    [convert_core_type_to_cpp_type] strips the first from the C++ type, but
    function bodies may still need them for [any_cast]; a parameter of
    quantified type is a deduced callable, which spells none of the second,
    so a call writes them. *)
val collect_core_type_index_tvars : 'p Core.Type.at -> IntSet.t

(** How C++ is given the variable of the quantifier [forall _, body]
    ({!Core.Instantiation}): [Deduced] when the first parameter the generic
    lambda takes (the first value arrow of [body]) is the variable itself, or
    an inductive's template parameter ({!Table.ind_param_vars}) at the
    variable ([ReqA<T>]); [Tagged] otherwise.  An index, an erased
    parameter, a mapped inductive's arguments and a family read at the
    variable ([E T], an event's index erased from its C++ type) deduce
    nothing.  [inductive kn] is the extracted inductive [kn].  Asked once,
    where the quantifier is written. *)
val quantifier_instantiation : inductive:(Names.MutInd.t -> Core.Inductive.t) -> 'p Core.Type.at -> Core.Instantiation.t

(** Every type variable index the Core type mentions, in any position -- the
    parameters a declaration has, as against the ones its C++ type spells. *)
val collect_core_tvars : 'p Core.Type.at -> IntSet.t

(** Arity of every type variable the given types apply to arguments, keyed by
    its 1-based de Bruijn index.  Such a variable is declared
    [template <typename> class], so it is spelled -- wherever it is declared
    and wherever a call supplies it -- as a bare template name. *)
val applied_core_tvar_arities : 'p Core.Type.at list -> (int, int) Hashtbl.t

(** The type variables the given types demand be declared
    [template <typename> class] rather than plain [typename].

    Core never names a higher-kinded variable bare -- every occurrence
    arrives already applied -- so "is it applied" is not the question.  Two
    things are: the variable is applied to an argument that survived erasure
    (no single plain [typename] stands for two different real arguments), or it
    sits in an argument position of a {i generated} type constructor, whose own
    header declares that position [template <typename> class].

    Neither holds for a family threaded through custom mappings: a custom
    mapping spells its own parameters, and the ones taking an event family take
    it at plain [typename], because the index it is applied at is erased.  For
    those the application can simply be taken back off. *)
val higher_kinded_core_tvars : 'p Core.Type.at list -> IntSet.t

(** The higher-kinded variables a declaration relaxes out of its head
    ({!relaxed_applied_core_tvars}): the parameter left at such a variable is
    a phantom defaulted to [void], the application it stood for deduced. *)
val relaxed_higher_kinded_tvars : 'p Core.Type.at -> IntSet.t

(** The type variables a declaration of type [core_ty] relaxes out of its
    template head: applied somewhere in the domains, and spelled nowhere
    unapplied and nowhere in the codomain.  {!Core_plan.Plan_templates.relax_applied_return}
    turns each such application into its own deduced parameter and leaves the
    original a phantom, so a call must not write a template name there. *)
val relaxed_applied_core_tvars : 'p Core.Type.at -> IntSet.t

(** The type variables [tys] uses as the event family of a reified tree.  Such
    a family is emitted as a plain struct, so there is no template name a call
    could ever pass for it, and {!higher_kinded_core_tvars} refuses the higher
    kind for one however it is applied elsewhere. *)
val event_family_core_tvars : 'p Core.Type.at list -> IntSet.t

(** [hkt_arg_core_tvar_arities tys] maps a type variable's index to the arity it
    is higher-kinded at because [tys] hands it, bare, to a position another
    constructor declares [template <typename> class].  Application is the
    usual evidence for the higher kind but not the only one. *)
val hkt_arg_core_tvar_arities : 'p Core.Type.at list -> (int * int) list

(** Whether a function type returns a type variable its arguments carry only as
    an inductive's type index ([eval : expr A -> A]).  Such a result cannot be
    a template parameter -- the branches return genuinely different types -- so
    it is erased to [std::any] and recovered at the call. *)
val result_is_index_only_tvar : 'p Core.Type.at -> bool

(** The variable {!result_is_index_only_tvar} finds, [Some n] for [Core.Type.Variable n]. *)
val index_only_result_tvar : 'p Core.Type.at -> int option

(** [explicit_tvar_prefix ~force_required cty] is how many leading template
    parameters of a signature of type [cty] a call must supply explicitly
    because the signature does not represent them. Only a leading run counts:
    C++ lets a call supply a prefix of the arguments and deduce the rest. *)
val explicit_tvar_prefix : ?force_required:IntSet.t -> Cpp_ir.Lowered.Type.t -> int
