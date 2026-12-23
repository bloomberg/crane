(** Erasure decisions, and the passes that finish a declaration after the
    seam.

    A value that crosses into a [std::any] has to be read back out at the shape
    it was written in, and how to do that is not always knowable where the cast
    is built.  This module owns that decision, and with it the single answer to
    "is this type spelled [std::any]".  Translation builds boxes and casts in
    CppIR ({!converting_ctor}, {!unbox}); everything after the seam
    ({!materialise}) rewrites the lowered declaration in CppIR. *)

open Names

(** {2 Axiom types}

    A Rocq axiom has no computational content, so its type extracts to
    [std::any].  The registry is populated from each unit's declarations
    before any of them is generated ({!Emit.Files.prepare_structure}). *)

(** Register a GlobRef as an axiom type. *)
val register_axiom_type : GlobRef.t -> unit

(** Whether a GlobRef has been registered as an axiom type. *)
val is_axiom_type_ref : GlobRef.t -> bool

(** {2 The boxedness oracle} *)

(** Names introduced by [using X = std::any;], accumulated in emission order. *)
val any_type_aliases : Id.Set.t ref

(** [is_any_shaped ty] — [ty] is spelled [std::any] in the generated
    code, whether directly, through a type modifier, through a [using] alias,
    or because it is an axiom type. *)
val is_any_shaped : 'p Cpp_ir.Type.t -> bool

(** [erase_type_to_any ty] is [ty] with each leaf erased and the containers
    it is made of kept: the cast target of an erased container field. *)
val erase_type_to_any : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t

(** [erased_list_shape ty] is the shape a value of list type [ty]
    physically has once it has been through a [std::any]: its elements were
    boxed one at a time, so the container holds [std::any] however concrete
    [ty]'s element type is.  Returns the list's global alongside the shape,
    because only a generated list has the converting constructor
    [List<A>(const List<_U>&)] that recovers the concrete-element container
    from it; a custom-extracted one stays flat.

    [None] for anything that is not a list, and for a list whose elements are
    erased already. *)
val erased_list_shape : Cpp_ir.Lowered.Type.t -> (Names.GlobRef.t * Cpp_ir.Lowered.Type.t) option

(** {2 Building and reading boxes}

    Three ways of writing a box down are always mistakes.  These are the only
    constructors of a translated [Box] and [Any_cast], and each is the
    identity on the term that would have been wrong, so none of the three
    arises. *)

(** [converting_ctor ty args] is the converting constructor [ty(args)].
    When [ty] is erased and there is one argument, that is a box.

    A box built around a box is two sites each believing they owned the
    boundary; the inner value is then unreachable, because the consumer casts
    once.  So boxing a box re-boxes what was inside it instead. *)
val converting_ctor : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Expr.t list -> Cpp_ir.Lowered.Expr.t

(** [empty_box] is the value an erased argument is passed as:
    [std::any{}].

    An argument extraction erased still occupies the slot of a parameter
    declared at the erased type, and that slot is evaluated, so it cannot hold
    the [Abort] a genuinely unreachable erased position gets. *)
val empty_box : Cpp_ir.Lowered.Expr.t

(** [returns_a_box e] -- [e] is a call whose result is declared
    [std::any]: of a method the registry says returns one, or through the
    erased convention. *)
val returns_a_box : Cpp_ir.Lowered.Expr.t -> bool

(** [unbox ty e] reads [e] back out of its box at type [ty].

    Two readings are no reading at all, and neither is built.  [any_cast] to
    an erased type does not unwrap the box -- it asks whether the box holds a
    {e further} box, and throws when it does not -- so an erased [ty] gives
    [e] itself. A cast applied straight to a freshly built box gives back
    the payload when its representation fits. Recovering a stored callable
    at a different signature keeps the box for the runtime adapter. *)
val unbox : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Expr.t -> Cpp_ir.Lowered.Expr.t

(** [unbox_tolerant ty e] is {!unbox} through the [crane_any_cast]
    runtime helper, which recovers a value component by component and passes
    through anything that was never boxed.  For a shape that is only knowable
    once C++ instantiates the surrounding template. *)
val unbox_tolerant : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Expr.t -> Cpp_ir.Lowered.Expr.t

(** Expand a planned read, preserving the box if the actual callable
    producer and the requested signature require an adapter. *)
val cast_box :
  tolerant:bool -> Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Expr.t -> Cpp_ir.Lowered.Expr.t

(** {2 The passes} *)

(** A type at the lowered phase. *)
type ty = Cpp_ir.Lowered.Type.t

(** A declaration at the lowered phase, before the seam. *)
type decl = Cpp_ir.Lowered.Decl.t

(** Check direct reads against visible boxed callable producers after
    rewriting. A strict read must use the producer's stored signature. *)
val check_boxed_callable_reads : decl -> unit

(** A declaration whose types are all spelled the way they will be written
    out: no type of unknown representation is left.

    This is the printable phase of a lowered declaration.  {!materialise} is
    its only producer, so a declaration cannot reach the passes that finish
    it, nor the printer, without having crossed the seam -- the invariant is
    carried by the type rather than re-checked. *)
type settled = private decl

(** [resolve_casts decl] rewrites every [any_cast] in [decl] to say which
    caster the printer should emit: dropped where the cast is the identity,
    a tolerant one where the shape is only knowable when C++ instantiates the
    surrounding template, and left alone otherwise.

    Call it on declarations in emission order: [using] aliases are recorded as
    they are met, mirroring where C++ would have them in scope. *)
val resolve_casts : settled -> settled

(** [bind_free_tvars decl] spells [std::any] every type variable a body names
    that nothing in scope declares -- the head's own parameters, the enclosing
    struct's and namespace's, the signature's, and any lambda's along the way.
    Only bodies are rewritten; a signature short of a parameter is the same
    defect but wants the opposite repair. *)
val bind_free_tvars : settled -> settled

(** [lower_boxed_reads decl] makes every read of a boxed value that the
    context needs at a concrete type an explicit unbox: at a custom
    template's arguments and scrutinee, and at each use of a custom pair
    match's branch parameter when the pair was boxed.  Which binders hold
    boxes is read off their declared types. *)
val lower_boxed_reads : settled -> settled

(** [supply_template_args decl] gives every inline mapping applied in
    [decl] -- a mapped type or global, a block template, a custom match --
    each type argument its template names.  Translation supplies those the
    application writes; where erasure dropped them, the ones it does not
    supply are erased, and are written down here as [std::any] rather than
    left for the printer to assume.  A type constructor named unapplied is
    not an application, and is left alone. *)
val supply_template_args : settled -> settled

(** [instantiate_foreign decl] instantiates every inline mapping [decl]
    applies whose text places its arguments itself: a mapped type becomes
    an instantiated foreign type, a mapped constant or a call of one an
    instantiated foreign expression, each hole pointing at the argument it is
    filled with and each [%elem] hole boxed or not -- not in the target type
    of a container cast for a callee generic over the element, whose
    declaration boxes nothing.  A mapping's block bound to a variable becomes
    the declaration of the variable, and each custom match is instantiated on
    its instantiated scrutinee. *)
val instantiate_foreign : Structured_operation.preparations -> settled -> settled

(** [expand_statements preparations decl] writes each use of a mapping
    performed by statements ({!Base.Mapping_operation.statements}) as them,
    where its value goes; {!instantiate_foreign} leaves it one operation on
    its arguments. *)
val expand_statements : Structured_operation.preparations -> settled -> settled

(** [bind_scrutinees_in_place decl]: a value bound to a variable only to be
    taken apart by the structured binding that follows is taken apart where
    it is computed, by value. *)
val bind_scrutinees_in_place : settled -> settled

(** [drop_local_derefs decl] is scalar replacement: a dereference opening a
    mapping's text, [*%arg(ref)], applied to a local's address, [&x] -- the
    view of a mapped identity {!Local_storage} keeps in a local -- is the
    local [x] itself, read or assigned; applied to the address of a
    dereference, [&*p] -- the view a mapping makes of a pointer-like owner
    -- it is [*p]. *)
val drop_local_derefs : settled -> settled

(** [drop_dead_stores decl]: a variable declared by value that nothing
    reads, only assigns -- a local scalar replacement leaves only ever set
    -- loses its assignments and, for a local, its declaration; a value that
    may have an effect is still evaluated. *)
val drop_dead_stores : settled -> settled

(** [propagate_copies decl]: a copy [T x = y;] of a local copied as its
    bits is dropped and what follows reads [y], where that reads the same
    value. *)
val propagate_copies : settled -> settled

(** [inline_single_uses decl]: a value bound to a variable only to be moved
    into the statement after it is computed there, where no order of
    evaluation changes and nothing converts it at the binding. *)
val inline_single_uses : settled -> settled

(** [build_list_literals decl]: a list written out in full is built by its
    inductive's list factory ({!List_literals}). *)
val build_list_literals : settled -> settled

(** [flatten_depth decl]: every expression of [decl] nested deeper than a
    compiler parses becomes a run of bindings ({!Depth.flatten}): after
    {!inline_single_uses}, which may nest one binding into the next. *)
val flatten_depth : settled -> settled

(** [drop_trailing_returns decl]: a [return;] ending a function's body,
    or a branch of the conditional or match ending it, is dropped
    ({!Branch_tails.drop_trailing_returns}). *)
val drop_trailing_returns : settled -> settled

(** [hoist_common_suffixes decl]: the plain statements both branches of an
    [if] end with are written once after it
    ({!Branch_tails.hoist_common_suffixes}). *)
val hoist_common_suffixes : settled -> settled

(** [order_branches decl]: a match of two constructors tests the one whose
    branch exits, or else the one whose branch binds nothing
    ({!Branch_tails.order_branches}). *)
val order_branches : settled -> settled

(** [flatten_exits decl]: an [else] branch after a [then] branch that never
    falls through follows the [if] ({!Branch_tails.flatten_exits}). *)
val flatten_exits : settled -> settled

(** [place_invoked decl]: a lambda invoked where a statement of [decl]
    stands is its statements ({!Invoked_lambdas}). *)
val place_invoked : settled -> settled

(** [drop_unread_answers decl]: a local lambda of [decl] whose answer nothing
    reads returns [void] ({!Unread_answers}). *)
val drop_unread_answers : settled -> settled

(** [choose_returns decl]: a choice between two returned values in [decl]
    returns the choice ({!Branch_tails.choose_returns}). *)
val choose_returns : settled -> settled

(** [drop_lent_moves u decl]: [decl], a declaration of the unit [u],
    without the moves into a [const] reference parameter
    ({!Plain_moves.drop_lent}). *)
val drop_lent_moves : Unit_plan.Context.t -> settled -> settled

(** Reads through a view bound by [const] reference ({!Borrowed_reads}). *)
val borrow_reads : settled -> settled

(** [shape_loops decl]: each loop of [decl] testing where it starts
    ({!Loop_shape}). *)
val shape_loops : settled -> settled

(** [sum_counted_loops decl]: each loop of [decl] adding a constant once
    per count written as the sum ({!Counted_sums}). *)
val sum_counted_loops : settled -> settled

(** [write_increments decl]: each statement of [decl] stepping a local by
    one written as the step ({!Increments}). *)
val write_increments : settled -> settled

(** [spell_contextually u decl]: what the context states is not spelled
    again ({!Contextual_spelling}), in a declaration of the unit [u]. *)
val spell_contextually : Unit_plan.Context.t -> settled -> settled

(** [lower_qualifiers decl] spells each type qualifying a member in value
    position as what the printer writes there: a named global becomes the
    value it names.  After {!instantiate_foreign}, which turns a mapped
    qualifier into its instantiated text first. *)
val lower_qualifiers : settled -> settled

(** [lower_pointer_slots u decl] writes each pointer of [decl], a
    declaration of the unit [u], in the slot its pointee is held in
    ({!Core_plan.Pointer_slot}): to a shared value, [crane::shared_box<T>] (and its
    allocation, [shared_box<T>::make]); to an inductive only a
    functor's instantiation knows the representation of,
    [crane::shared_or_t<T, P>] with [P] the ordinary pointer.  Afterwards a
    shared pointer is an ordinary pointer, and the printer reads no
    representation fact to spell one.  An arena allocation in a unit of
    non-atomic pointers becomes its pointer's own factory. *)
val lower_pointer_slots : Unit_plan.Context.t -> settled -> settled

(** [mark_unused_bindings decl] records, for each field a match branch binds,
    whether the branch's finished body or conditions read it; one that is not
    read is written as the placeholder [_].  A branch that reads none of its
    fields binds none, nor the alternative.  A match marked owned none of
    whose branches moves out of, assigns or takes apart what it binds
    borrows instead: its fields are [const] views.  Before {!name_scrutinees}, which
    holds no scrutinee for a lone exhaustive branch that binds nothing. *)
val mark_unused_bindings : settled -> settled

(** [name_scrutinees decl] declares the local each match holds a computed
    scrutinee in, in front of the match, and has the match read that local:
    a variant read through a computed object ([e->v()]) binds the object
    ([auto&& _sv = e;]), any other computed scrutinee is bound whole
    ([const auto& _sv = e;]).  The local is named after the match's first
    binding variable, so two matches in one scope declare different names.
    Afterwards every match reads a local or the receiver, and the printer
    names nothing. *)
val name_scrutinees : settled -> settled

(** [capture_scrutinees decl]: a stored lambda in a branch of a borrowing
    match on a shared variant, reading every field the branch binds and
    moving none, captures the scrutinee and binds the fields again inside,
    where copying the fields costs more counts than copying the scrutinee. *)
val capture_scrutinees : settled -> settled

(** [narrow_captures decl]: a stored lambda reading a local record only
    through at most half its fields captures those fields, each bound by
    reference in front of the statement holding it, instead of the whole
    record. *)
val narrow_captures : settled -> settled

(** [decide_captures decl] writes down each lambda's capture from how it
    holds its scope and what its finished body names: nothing, by
    reference, or by copy -- [this] and the moved variables included, and
    whether it is called at most once: a suspension's thunk, which then
    becomes its type's [lazy_] factory applied to the thunk.  A variable
    worth moving that is [const] where a by-copy lambda is written is copied
    into a capture of its own, so that moving the closure moves it.  After
    every pass that changes a body. *)
val decide_captures : settled -> settled

(** [invoke_capturing_initialisers decl] has each variable [decl] declares
    whose initialiser holds a lambda that captures (as decided:
    {!decide_captures}) initialised by a lambda capturing nothing that
    returns it, invoked in place: [[]() { return e; }()]; one that is a
    lambda invoked in place already is that lambda, capturing nothing.  A lambda with a
    capture is ill-formed outside a block scope, where a struct's static
    member and a namespace variable are initialised; the outer lambda's
    body is one, and so is a function-local static's, where the wrapping
    is redundant and harmless.  So it is a function of the declaration,
    not of where it is written. *)
val invoke_capturing_initialisers : settled -> settled

(** [name_template_params decl]: [decl]'s template parameters named for
    the reader ({!Template_names.decl}). *)
val name_template_params : settled -> settled

(** [name_own_members u decl]: the members of their own struct the member
    definitions of [decl], of the unit [u], name, bare ({!Own_members}). *)
val name_own_members : Unit_plan.Context.t -> settled -> settled

(** [name_injected decl]: in a struct's own body, each type it declares
    named bare ({!Injected_names}). *)
val name_injected : settled -> settled

(** [instantiate_type u ty] instantiates the mappings [ty] applies, as
    {!instantiate_foreign} does a declaration's: for a type written outside
    every declaration, a record's field -- and writes each pointer in its
    slot, as {!lower_pointer_slots} does in the unit [u]. *)
val instantiate_type : Unit_plan.Context.t -> ty -> ty

(** [type_pieces r text tys] is the type mapping [r]'s [text] applied at
    [tys] in pieces, each [%elem] hole boxed or not as {!instantiate_type}
    decides it: for a type written where no type holds it, a module type's
    concept. *)
val type_pieces : Names.GlobRef.t -> string -> ty list -> Cpp_ir.Foreign.piece list

(** [lower_method_calls u decl] writes each call of a function the method
    registry made a member of its receiver's struct as the method call it
    is: the receiver taken out of the argument list, reached with [.] or
    [->], and the template arguments the struct carries left off.  Every
    other reference to such a function names it as a value, and becomes the
    lambda calling it on its receiver.  The methods' plans are the unit
    [u]'s. *)
val lower_method_calls : Unit_plan.Context.t -> settled -> settled

(** [lower_projections decl] writes each record projection the same way:
    applied to its record, as the projection reading its field; named as a
    value, as the lambda reading it from its argument.  After
    {!lower_method_calls}, so a projection made a method of its record is
    called as one. *)
val lower_projections : settled -> settled

(** [lower_conditionals decl] writes a lambda invoked at once that only
    chooses between two values -- a match of one alternative against the
    rest, an [if], or a mapped two-way case whose template is an [if] -- as
    the conditional expression it computes.  A choice with a string literal
    in a branch keeps its lambda, whose return type converts the literal.  A
    lambda returning a function type converts each branch to it, as its
    [return]s did: two callables have no common type of their own. *)
val lower_conditionals : settled -> settled

(** [lower_access_moves decl] moves what a member read reads rather than
    the object it reads it from: [std::move(x).f] is [std::move(x.f)],
    through [.] and [->] alike, and a member function is called on the
    object itself, so a move of its receiver goes.  Last, after every pass
    that writes a move or a member read. *)
val lower_access_moves : settled -> settled

(** [decide_constexpr decl] decides, for every function, method and variable
    [decl] defines, whether it may be [constexpr]: one whose signature is
    made of C++ literal types, so a value of it can be a constant expression
    -- not an allocation, not [void], not a type known only at
    instantiation, not an axiom's type (whose stubs throw), not
    [std::function] or [decltype].  Last, once every type is final. *)
val decide_constexpr : settled -> settled

(** [immortal_globals decl]: under [Set Crane SharedVariant], each global
    [decl] defines whose type is not a literal type initialised through
    [crane::immortal], so every block it holds is never counted or freed.
    After {!decide_constexpr}. *)
val immortal_globals : settled -> settled

(** [materialise decl] settles every type of unknown representation in
    [decl] into [std::any].

    An unknown representation is the honest answer while a type is still
    being inferred: it prints as [std::any] but licenses no box and no cast.
    Writing [std::any] down in a header is the act that decides the
    representation, and from then on the value {e is} boxed.  Doing it once
    on the way out of translation saves every declaration emitter from
    having to remember {!Base.Type_util.materialise_opaque}, and is
    print-neutral by construction.

    So is the type of a variable a branch of a custom match binds, where it
    has no C++ spelling: a type from a module [Crane Extract Skip Module]
    left out has no declaration to name, and the honest answer is that the
    type is not known, which [std::any] says.  A template reading the
    binder's type can then treat the two cases alike.  A [Crane Extract
    Skip] behind it is warned about. *)
val materialise : decl -> settled

(** Whether a custom match in [decl] writes down a binder's type that C++
    cannot spell, which {!materialise} would have made [std::any]. *)
val writes_unspellable_binder : settled -> bool
