(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The passes a declaration goes through between translation and the
    printer.  See [cpp_pipeline.mli]. *)

(** {2 Tracing}

    [CRANE_TRACE_PASSES] names declarations to trace through {!finish}: all
    of them when it is [1], otherwise those whose name contains it.  For each,
    one line reports which passes changed the declaration and how many nodes
    it held before and after -- enough to see which pass did something,
    without a printer, whose queues a dump would disturb. *)

(** [CRANE_TRACE_PASSES], read once. *)
let trace_pattern = lazy (Sys.getenv_opt "CRANE_TRACE_PASSES")

(** The name of [decl] if [CRANE_TRACE_PASSES] asks for it. *)
let traced decl =
  match Lazy.force trace_pattern with
  | None | Some "" -> None
  | Some pattern ->
    (* An unnamed declaration -- an assignment, an alias, a group -- is named
       by what it declares. *)
    let rec names : Cpp_ir.Lowered.Decl.t -> _ = function
      | Namespace (None, ds) -> List.concat_map names ds
      | Template (_, _, d) -> names d
      | Merged_struct_members {ref_ = r; _} | Enum {ref_ = r; _} | Variable {ref_ = r; _} -> [r]
      | Type_alias {name = r; _} -> [r]
      | d -> Option.List.cons (Cpp_ir.Globrefs.declared d) []
    in
    let name =
      match names decl with
      | [] -> "<anonymous>"
      | rs ->
        String.concat ", "
          (List.map (fun r -> Pp.string_of_ppcmds (Base.Table.safe_pr_global r)) rs)
    in
    let contains s sub =
      let n = String.length s and m = String.length sub in
      let rec at i = i + m <= n && (String.sub s i m = sub || at (i + 1)) in
      at 0
    in
    if pattern = "1" || contains name pattern then Some name else None

(** How many expressions, statements and types [d] holds. *)
let node_count (d : Cpp_ir.Lowered.Decl.t) =
  let n = ref 0 in
  let rec fe e =
    incr n;
    Cpp_ir.Map.expr (rw ()) e
  and fs s =
    incr n;
    Cpp_ir.Map.stmt (rw ()) s
  and ft t =
    Cpp_ir.Types.map
      (fun t ->
        incr n;
        t )
      t
  and rw () = Cpp_ir.Map.make ~expr:fe ~stmt:fs ~type_:ft () in
  ignore (Cpp_ir.Map.decl (rw ()) d);
  !n

(** The global a declaration is about, if it has one, as an error names
    it. *)
let rec decl_globref : Cpp_ir.Lowered.Decl.t -> Names.GlobRef.t option = function
  | Template (_, _, inner) -> decl_globref inner
  | Function f -> Some (fst f.path.outer)
  | Struct s -> Some s.ref_
  | Member_definition m -> Some m.owner
  | Namespace (w, _) -> Option.map (fun (w : Cpp_ir.Decl.Namespace.wrapper) -> w.ref_) w
  | _ -> None

(** A pass over a declaration on its way to the seam. *)
let on_decl = Base.Pipeline_trace.pass

(** The passes below that discharge an {!obligation}, named once so that
    the list of obligations refers to the pass rather than to its name. *)
let constraints = on_decl "constraints" Constraints.settle

let casts = Base.Pipeline_trace.pass "casts" Erasure.resolve_casts
let free_tvars = Base.Pipeline_trace.pass "free_tvars" Erasure.bind_free_tvars
let boxed_reads = Base.Pipeline_trace.pass "boxed_reads" Erasure.lower_boxed_reads
let template_args = Base.Pipeline_trace.pass "template_args" Erasure.supply_template_args
(* The method calls of a declaration of the unit [u]. *)
let method_calls u = Base.Pipeline_trace.pass "method_calls" (Erasure.lower_method_calls u)
let projections = Base.Pipeline_trace.pass "projections" Erasure.lower_projections
let conditionals = Base.Pipeline_trace.pass "conditionals" Erasure.lower_conditionals
let access_moves = Base.Pipeline_trace.pass "access_moves" Erasure.lower_access_moves
let constexpr = Base.Pipeline_trace.pass "constexpr" Erasure.decide_constexpr
let immortal_globals = Base.Pipeline_trace.pass "immortal_globals" Erasure.immortal_globals

(** A value bound only to be taken apart is taken apart where it is
    computed ({!Erasure.bind_scrutinees_in_place}). *)
let scrutinee_bindings = Base.Pipeline_trace.pass "scrutinee_bindings" Erasure.bind_scrutinees_in_place

let foreign_name = "foreign"
let foreign preparations = Base.Pipeline_trace.pass foreign_name (Erasure.instantiate_foreign preparations)

(** The mappings performed by statements written where their value goes
    ({!Erasure.expand_statements}): after the passes that move values and
    bindings about, which read a use as the one operation it is, and before
    {!flat_exits}, which writes a branch after an exit after the [if]. *)
let mapping_statements preparations = Base.Pipeline_trace.pass "mapping_statements" (Erasure.expand_statements preparations)

(** A lambda invoked where a statement stands, written as its statements
    ({!Invoked_lambdas}): after {!mapping_statements}, whose statements it
    may then hold, and before {!flat_exits}. *)
let invoked_lambdas = Base.Pipeline_trace.pass "invoked_lambdas" Erasure.place_invoked

(** A local lambda performed only for what it does returns [void]
    ({!Unread_answers}). *)
let unread_answers = Base.Pipeline_trace.pass "unread_answers" Erasure.drop_unread_answers

(** A local's address dereferenced, written once the mappings' texts are,
    is the local itself ({!Erasure.drop_local_derefs}). *)
let local_derefs = Base.Pipeline_trace.pass "local_derefs" Erasure.drop_local_derefs

(** A variable only ever assigned, which scalar replacement leaves, is not
    kept ({!Erasure.drop_dead_stores}). *)
let dead_stores = Base.Pipeline_trace.pass "dead_stores" Erasure.drop_dead_stores

(** A loop adding a constant once per count is the sum: after {!foreign},
    which writes a successor's addition as the operator, and before
    {!copies}, which takes [T x = n;] for the copy it then is
    ({!Erasure.sum_counted_loops}). *)
let counted_sums = Base.Pipeline_trace.pass "counted_sums" Erasure.sum_counted_loops

(** A copy of a local copied as its bits is the local
    ({!Erasure.propagate_copies}). *)
let copies = Base.Pipeline_trace.pass "copies" Erasure.propagate_copies

(** A value moved once into the next statement is computed there
    ({!Erasure.inline_single_uses}). *)
let single_uses = Base.Pipeline_trace.pass "single_uses" Erasure.inline_single_uses

(** A list written out in full is built by its inductive's list factory
    ({!List_literals}), before {!depth} would split it. *)
let list_literals = Base.Pipeline_trace.pass "list_literals" Erasure.build_list_literals

(** An expression nested deeper than a compiler will parse becomes a run of
    bindings, everything shallower left as it stands: after {!single_uses},
    the last pass that nests one expression into another
    ({!Erasure.flatten_depth}). *)
let depth = Base.Pipeline_trace.pass "depth" Erasure.flatten_depth

(** A [return;] that ends a function's body, or a branch of the
    conditional that ends it, is where control goes anyway; statements both
    branches of an [if] end with are written once after it
    ({!Branch_tails}).  After {!foreign}, which makes a match on a [bool]
    the [if] it is. *)
let trailing_returns = Base.Pipeline_trace.pass "trailing_returns" Erasure.drop_trailing_returns
let common_suffixes = Base.Pipeline_trace.pass "common_suffixes" Erasure.hoist_common_suffixes

(** A store the variable of which is read no more once {!trailing_returns}
    drops a conditional whose branches were left empty, its condition the
    read, is not kept ({!Erasure.drop_dead_stores}): after
    {!common_suffixes}, before {!unused_bindings} and the printer, which
    leave unnamed a parameter its body does not read. *)
let exit_dead_stores = Base.Pipeline_trace.pass "exit_dead_stores" Erasure.drop_dead_stores

(** An [else] branch after a [then] branch that never falls through follows
    the [if]: after {!common_suffixes}, which may leave an [if] with no
    [else]. *)
let flat_exits = Base.Pipeline_trace.pass "flat_exits" Erasure.flatten_exits

(** A match of two constructors tests the one whose branch exits, or else
    the one whose branch binds nothing: before {!flat_exits}, which writes
    the branch after an exit after the match
    ({!Erasure.order_branches}). *)
let branch_order = Base.Pipeline_trace.pass "branch_order" Erasure.order_branches

(** A choice between two returned values returns the choice: after
    {!flat_exits}, which writes the second after the [if]
    ({!Erasure.choose_returns}). *)
let return_choices = Base.Pipeline_trace.pass "return_choices" Erasure.choose_returns

(** A loop tests where it starts, and takes its next values where it
    assigns them ({!Erasure.shape_loops}): before {!trailing_returns},
    which drops a [return;] the loop's exit leaves at the end. *)
let loop_shape = Base.Pipeline_trace.pass "loop_shape" Erasure.shape_loops

(** A local stepped by one is written as the step ({!Erasure.write_increments}). *)
let increments = Base.Pipeline_trace.pass "increments" Erasure.write_increments

(** A move into a [const] reference parameter is no move: after
    {!single_uses}, which reads it as a last use ({!Erasure.drop_lent_moves}). *)
let lent_moves u = Base.Pipeline_trace.pass "lent_moves" (Erasure.drop_lent_moves u)

(** A local copied out of storage a variable owns, read through a view, is
    a [const] reference to it while nothing can change the storage: after
    {!single_uses}, which may put the read where it is used instead
    ({!Borrowed_reads}). *)
let borrowed_reads = Base.Pipeline_trace.pass "borrowed_reads" Erasure.borrow_reads

(** What a declaration, a return type, an assignment, an index or an
    operand states is not spelled again: a numeral is spelled bare, a
    saturating operator's type is deduced ({!Contextual_spelling}).  After
    {!foreign}, which lowers the operators of a structured mapping. *)
let contextual_spelling u = Base.Pipeline_trace.pass "contextual_spelling" (Erasure.spell_contextually u)

let qualifiers = Base.Pipeline_trace.pass "qualifiers" Erasure.lower_qualifiers
(* The slots of the pointers of a declaration of the unit [u]. *)
let pointer_slots u = Base.Pipeline_trace.pass "pointer_slots" (Erasure.lower_pointer_slots u)
let unused_bindings = Base.Pipeline_trace.pass "unused_bindings" Erasure.mark_unused_bindings
let scrutinees = Base.Pipeline_trace.pass "scrutinees" Erasure.name_scrutinees
let capture_scrutinees = Base.Pipeline_trace.pass "capture_scrutinees" Erasure.capture_scrutinees
let narrow_captures = Base.Pipeline_trace.pass "narrow_captures" Erasure.narrow_captures
let captures = Base.Pipeline_trace.pass "captures" Erasure.decide_captures
let initialisers = Base.Pipeline_trace.pass "initialisers" Erasure.invoke_capturing_initialisers
let template_names = Base.Pipeline_trace.pass "template_names" Erasure.name_template_params
(* The members of its own struct a member definition of the unit [u] names. *)
let own_members u = Base.Pipeline_trace.pass "own_members" (Erasure.name_own_members u)
(* In a struct's own body, the types it declares named bare. *)
let injected_names = Base.Pipeline_trace.pass "injected_names" Erasure.name_injected

let coercions = on_decl "coercions" Coercions.decl

type control_check = unit:Unit_plan.Context.t -> Cpp_ir.Lowered.Decl.t -> unit

(** Every pass before the {!Erasure} seam, in the order they run, over a
    declaration of the unit [u]. *)
let lowered_passes ~check_control preparations u : Cpp_ir.Lowered.Decl.t Base.Pipeline_trace.pass list =
  [ (* Control is lowered as it is generated, from its ControlIR
       ({!Control_to_cpp.Lower}): nothing is left here to lower.  Under
       [CRANE_CHECK_IR] what is emitted must be what control lowering
       recorded deciding, every loop the plan commits to decided, and no
       lowered loop still makes a call it takes. *)
    on_decl "control" (fun d ->
        if Base.Probe.checking () then check_control ~unit:u d;
        d );
    (* Every value lowering put in a slot is adapted as its coercion plans
       ({!Coercions.expand}), innermost first: from here on an adapter is
       the code it is. *)
    coercions;
    (* Closures made and used in one place become the code they stand for.
       The moves they hold were decided over Core, the arguments a local
       fixpoint applied in place binds its parameters to in order
       ({!Ownership_ir.Region.evaluated_first}). *)
    on_decl "local_closures" Local_closures.transform_decl;
    (* A function's constants are declared once at its top, now that nothing
       moves code between functions -- and before the passes that rewrite what
       an initialiser holds: [depth] splits a deep one into bindings, which in
       a static's initialiser run once. *)
    on_decl "constants" Constants.decl;
    (* The temporaries Normalize named for loopification and loopification did
       not need go back where they are read. *)
    on_decl "temporaries" Temporaries.decl;
    (* An argument a mapping would splice, and so evaluate, more than once is
       named once -- after the temporaries went back, so that none of them is
       put back into the text that repeats it. *)
    on_decl "shared_args" (Shared_args.transform_decl preparations);
    (* An argument its callee writes or replaces in place binds a mutable
       lvalue: one that is not a variable the caller may write is
       materialised for the call. *)
    on_decl "in_place_args" (In_place_args.transform_decl u);
    (* An argument taken as a typed mapping's view is converted by the
       mapping's declared conversions; a borrowed view escaping its owner is
       materialised. *)
    on_decl "view_args" (View_args.transform_decl u);
    (* A fresh identity used only through its views, and only where it is
       created, is held in a local instead of its canonical owner. *)
    on_decl "local_storage" Local_storage.transform_decl;
    (* A copy of a by-value parameter that is its last use -- a loop's
       variable -- is the parameter itself. *)
    on_decl "param_copies" Param_copies.transform_decl;
    (* A string literal where C++ deduces the type is the string object, not
       the character array. *)
    on_decl "deduced_literals" Deduced_literals.transform_decl;
    (* Small local simplifications, each removing something. *)
    on_decl "simplify" Simplify.transform_decl;
    (* A returned value is moved by the language; writing the move there
       only suppresses copy elision. *)
    on_decl "return_moves" Return_moves.drop_return_moves;
    (* So is a move of a local copied as its bits: it is a copy. *)
    on_decl "plain_moves" Plain_moves.transform_decl;
    (* Which callable parameters keep a constraint is decided here, with the
       body that decides it in hand; the printer writes what it is given. *)
    constraints ]

(** Writing a type down is what decides its representation, so the unknown
    representations are settled before anything reads the declaration as final.
    Crossing this seam is what gives {!Erasure.settled}, the printer's
    input type. *)
let seam = "materialise"

(** Every pass after the seam, in the order they run, over a declaration of
    the unit [u]. *)
let settled_passes u : Erasure.settled Base.Pipeline_trace.pass list =
  [ casts;
    (* With the heads final, a body naming a type variable no head declares
       is a name nothing in scope introduces; spell it [std::any] rather than
       emit it. *)
    free_tvars;
    (* With every type final, a read of a boxed value the context needs at a
       concrete type is written down. *)
    boxed_reads;
    (* A type argument a mapping's template names and the call does not
       supply was erased, and is written down as one. *)
    template_args;
    (* A call of a methodified function becomes the member call it is, so
       the printer spells the call it is given. *)
    method_calls u;
    (* So does a projection, applied or named as a value. *)
    projections;
    (* A lambda invoked only to choose between two values is the choice. *)
    conditionals;
    (* A member read moves the member, not the object it is read from. *)
    access_moves;
    (* With every type final, which definitions may be [constexpr]. *)
    constexpr;
    (* And which globals hold blocks to make immortal. *)
    immortal_globals ]

(** With the declaration resolved, each mapping's text is instantiated on
    the way to the printer: what is left to it is to write the pieces.  The
    checks of what a declaration moves and borrows read the instantiated
    pieces, a pair projection's included.
    A function's trailing [return;] is dropped, and what both branches of
    an [if] end with is written once after it.  A loop tests where it
    starts.  A type qualifying a member in value position is spelled as the value it
    names.  A pointer is written in the slot its pointee is held in.  A match field
    its branch does not read is marked, to be written [_].  Each
    match's computed scrutinee is declared, named, in front of it.  A
    lambda reading a few fields of a local record captures those fields.
    With every body final, what each lambda captures is written down; last, an
    initialiser holding a lambda that captures is invoked in place; and a
    local stepped by one is written as the step.  Once the template
    parameters are named, a member definition names the members of its own
    struct bare.  [u] is
    the unit the declaration is of. *)
let instantiation_passes preparations u =
  [scrutinee_bindings; foreign preparations; local_derefs; dead_stores; counted_sums; copies; single_uses; lent_moves u; borrowed_reads; list_literals; depth; loop_shape; trailing_returns; common_suffixes; exit_dead_stores; branch_order; mapping_statements preparations; invoked_lambdas; unread_answers; flat_exits; return_choices; contextual_spelling u; qualifiers; pointer_slots u; unused_bindings; scrutinees; capture_scrutinees; narrow_captures; captures; initialisers; increments; template_names; own_members u; injected_names]

let pass_names =
  let preparations = Structured_operation.create_preparations () in
  Base.Pipeline_trace.names (lowered_passes ~check_control:(fun ~unit:_ _ -> ()) preparations (Unit_plan.Context.detached ()))
  @ [seam]
  @ Base.Pipeline_trace.names (settled_passes (Unit_plan.Context.detached ()))
  @ Base.Pipeline_trace.names (instantiation_passes preparations (Unit_plan.Context.detached ()))

(** {2 What the printer is not owed}

    A declaration leaves translation owing the printer decisions C++ cannot
    be handed undecided ({!Cpp_ir.Representation_obligation}).  Each is
    discharged by one pass above, and {!Erasure.settled} claims that by
    the end none is outstanding. *)
type obligation = Cpp_ir.Representation_obligation.t

(** Every obligation, each checked by {!owes}. *)
let obligations = Cpp_ir.Representation_obligation.all

(** Whether [o] is checked before the instantiation passes rather than on
    the declaration the printer is handed.  A choice is recognised by the
    shape of its lambda's body, and {!scrutinees} reshapes that body --
    naming a match's computed scrutinee puts a declaration in front of the
    match -- so on the final declaration a second run of {!conditionals}
    finds nothing to do whether or not the first paid what it owed.  A
    typed mapping's type is instantiated without the type arguments it does
    not write ([itree E R] as [ITree<R>]), so a variable a signature binds
    only there is bound before instantiation and not after: {!free_tvars} is
    checked where it ran. *)
let checked_before_instantiation : obligation -> bool = function
  | Unlowered_conditional | Free_type_variable -> true
  | _ -> false

(** What [o] is and the pass that owes it, as a failed check reports it. *)
let describe : obligation -> string = function
  | Unresolved_type -> "an undetermined type (Obligation Unresolved_type), owed by the pass that wrote it"
  | Unlowered_coercion -> "an unexpanded coercion, owed by " ^ coercions.name
  | Opaque_type -> "an unsettled representation (Obligation Opaque_type), owed by " ^ seam
  | Unspellable_binder -> "a custom match binder's unspellable type, owed by " ^ seam
  | Unsettled_callable -> "an unsettled callable constraint, owed by " ^ constraints.name
  | Unresolved_cast -> "an unresolved cast, owed by " ^ casts.name
  | Free_type_variable -> "an undeclared type variable, owed by " ^ free_tvars.name
  | Implicit_boxed_read -> "an implicit boxed read, owed by " ^ boxed_reads.name
  | Missing_template_argument -> "a mapping's unsupplied type argument, owed by " ^ template_args.name
  | Unlowered_method_call ->
    "a method called as a function, owed by " ^ (method_calls (Unit_plan.Context.detached ())).name
  | Unlowered_projection -> "a projection called as a function, owed by " ^ projections.name
  | Unlowered_conditional -> "a choice written as an invoked lambda, owed by " ^ conditionals.name
  | Move_under_access -> "a member read of a moved object, owed by " ^ access_moves.name
  | Undecided_constexpr -> "an undecided constexpr eligibility, owed by " ^ constexpr.name
  | Uninstantiated_mapping -> "an uninstantiated mapping, owed by " ^ foreign_name
  | Unlowered_qualifier -> "a type qualifier in value position, owed by " ^ qualifiers.name
  | Unslotted_pointer -> "a pointer's unchosen slot, owed by " ^ (pointer_slots (Unit_plan.Context.detached ())).name
  | Unnamed_scrutinee -> "a match's unnamed scrutinee, owed by " ^ scrutinees.name
  | Undecided_capture -> "an undecided lambda capture, owed by " ^ captures.name
  | Capture_outside_a_block -> "a capturing lambda in an initialiser, owed by " ^ initialisers.name

(** Whether [decl] writes down a type [p] holds of, a carrier abstraction's
    body included. *)
let mentions p (decl : Erasure.settled) =
  let exception Found in
  let ft t = if Cpp_ir.Children.exists_type p t then raise_notrace Found else t in
  let rec fe e = Cpp_ir.Map.expr (rw ()) e
  and fs s = Cpp_ir.Map.stmt (rw ()) s
  and rw () = Cpp_ir.Map.make ~expr:fe ~stmt:fs ~type_:ft () in
  match ignore (Cpp_ir.Map.decl (rw ()) (decl :> Cpp_ir.Lowered.Decl.t)) with
  | () -> false
  | exception Found -> true

(** Whether [decl] still owes [o].  Every pass that discharges an obligation
    leaves nothing for a second run to do, so a declaration that has paid one
    is a fixed point of the pass that pays it -- a check that cannot drift
    from what the pass decides.  [u] is the unit the declaration is of. *)
let owes u (decl : Erasure.settled) (o : obligation) =
  let d = (decl :> Cpp_ir.Lowered.Decl.t) in
  let rewrites (p : Erasure.settled Base.Pipeline_trace.pass) = compare (p.run decl) decl <> 0 in
  match o with
  | Unresolved_type -> mentions (function Obligation Unresolved_type -> true | _ -> false) decl
  | Opaque_type -> mentions (function Obligation Opaque_type -> true | _ -> false) decl
  | Unspellable_binder -> Erasure.writes_unspellable_binder decl
  | Unsettled_callable -> compare (constraints.run d) d <> 0
  | Unlowered_coercion -> compare (coercions.run d) d <> 0
  | Unresolved_cast -> rewrites casts
  | Free_type_variable -> rewrites free_tvars
  | Implicit_boxed_read -> rewrites boxed_reads
  | Missing_template_argument -> rewrites template_args
  | Unlowered_method_call -> rewrites (method_calls u)
  | Unlowered_projection -> rewrites projections
  | Unlowered_conditional -> rewrites conditionals
  | Move_under_access -> rewrites access_moves
  | Undecided_constexpr -> rewrites constexpr
  | Uninstantiated_mapping -> rewrites (foreign (Structured_operation.create_preparations ()))
  | Unlowered_qualifier -> rewrites qualifiers
  | Unslotted_pointer -> rewrites (pointer_slots u)
  | Unnamed_scrutinee -> rewrites scrutinees
  | Undecided_capture -> rewrites captures
  | Capture_outside_a_block -> rewrites initialisers

(** [check_settled u obligations decl] fails if [decl], of the unit [u], still owes any of
    [obligations]: called with those {!checked_before_instantiation} once the
    settled passes have run, and with the rest on what the printer is handed,
    so that between them [decl] owes the printer nothing.

    The claim is about the {e whole} declaration and so cannot be carried by
    the type of its root, which is why it is checked here rather than enforced
    by construction.  The check runs only under [CRANE_CHECK_IR], set by the
    test suite: it re-runs the discharging passes over every declaration, and
    it protects an invariant the compiler is meant to establish rather than
    one a user's input can break.  The declaration is named as {!Base.Table} names
    any global, since one a pass generated -- a lifted helper -- is not in the
    name table [Printer.pr_global] reads, and would fail the report itself. *)
let check_settled u obligations (decl : Erasure.settled) =
  match List.filter (owes u decl) obligations with
  | [] -> ()
  | owed ->
    CErrors.user_err
      Pp.(
        str "Crane: a declaration reached the printer owing "
        ++ prlist_with_sep (fun () -> str "; ") (fun o -> str (describe o)) owed
        ++
        match decl_globref (decl :> Cpp_ir.Lowered.Decl.t) with
        | Some r -> str " in " ++ Base.Table.safe_pr_global r
        | None -> mt () )

(** [resolved d] is [d], which owes the printer nothing, at the phase that
    says so. *)
let resolved (d : Erasure.settled) =
  match Cpp_ir.Resolve.decl (d :> Cpp_ir.Lowered.Decl.t) with
  | d -> d
  | exception Cpp_ir.Resolve.Owed form ->
    CErrors.anomaly
      Pp.(
        str "Crane: a declaration reached the printer holding " ++ str form
        ++ str ", which only a lowered declaration may hold"
        ++
        match decl_globref (d :> Cpp_ir.Lowered.Decl.t) with
        | Some r -> str " in " ++ Base.Table.safe_pr_global r
        | None -> mt () )

(* [resolve_with what resolve x] is [x] at the resolved phase; a form that
   only a lowered value may hold is an anomaly naming [what]. *)
let resolve_with what resolve x =
  match resolve x with
  | x -> x
  | exception Cpp_ir.Resolve.Owed form ->
    CErrors.anomaly
      Pp.(str "Crane: " ++ str what ++ str ": " ++ str form
          ++ str ", which only a lowered declaration may hold, survived resolution")

let resolve_type ~what t = resolve_with what Cpp_ir.Resolve.type_ t
let resolve_expr ~what e = resolve_with what Cpp_ir.Resolve.expr e

let spell_type t =
  resolve_type ~what:"a type written outside every finished declaration"
    (Cpp_ir.Types.rewrite (function Cpp_ir.Type.Obligation Opaque_type -> Some Any | _ -> None) t)

(* Under [CRANE_CHECK_IR] the obligations are checked in two halves around
   the instantiation passes ({!checked_before_instantiation}), and the
   instantiated declaration is checked for what it borrows and moves
   ({!Borrow_projection.check_decl}, {!Ownership_ir.Move_check.check_decl}).
   The parameter modes the declaration records are checked against its
   declared types as lowering leaves it and as the printer is handed it
   ({!Ownership_ir.Move_check.check_modes}). *)
(* Under [CRANE_CHECK_IR]: lowering declares every [auto] variable with
   what it synthesised for the initialiser ({!Cpp_ir.Typed.bind}), so a
   lowered declaration holds no [Declare (Auto, _)]. *)
let check_deduced_bindings (d : Cpp_ir.Lowered.Decl.t) =
  let rec fs (s : Cpp_ir.Lowered.Stmt.t) =
    ( match s with
    | Bind_variable (x, Declare (Auto, _), _) ->
      Base.Probe.violation "deduced binding"
        Pp.(str "the lowered variable " ++ Names.Id.print x ++ str " is declared auto without its type")
    | _ -> () );
    Cpp_ir.Map.stmt (rw ()) s
  and rw () = Cpp_ir.Map.make ~expr:(fun e -> Cpp_ir.Map.expr (rw ()) e) ~stmt:fs ~type_:Fun.id () in
  ignore (Cpp_ir.Map.decl (rw ()) d)

let finish ~check_control u decl =
  let trace = traced decl in
  let steps = ref [] in
  let note name before after =
    if trace <> None then
      steps :=
        ( if compare before after = 0 then name ^ " unchanged"
          else Printf.sprintf "%s %d -> %d" name (node_count before) (node_count after) )
        :: !steps
  in
  let run : type a. (a -> Cpp_ir.Lowered.Decl.t) -> a Base.Pipeline_trace.pass list -> a -> a =
   fun inj passes d ->
    List.fold_left
      (fun d (p : _ Base.Pipeline_trace.pass) ->
        let d' = p.run d in
        note p.name (inj d) (inj d');
        d' )
      d passes
  in
  let checking = Sys.getenv_opt "CRANE_CHECK_IR" <> None in
  if checking then begin
    Ownership_ir.Move_check.check_modes decl;
    check_deduced_bindings decl
  end;
  let preparations = Structured_operation.create_preparations () in
  let decl = run Fun.id (lowered_passes ~check_control preparations u) decl in
  if checking then check_deduced_bindings decl;
  let settled = Erasure.materialise decl in
  let inj (d : Erasure.settled) = (d :> Cpp_ir.Lowered.Decl.t) in
  note seam decl (inj settled);
  let decl = run inj (settled_passes u) settled in
  let early, late = List.partition checked_before_instantiation obligations in
  if checking then check_settled u early decl;
  let decl = run inj (instantiation_passes preparations u) decl in
  if checking then begin
    Erasure.check_boxed_callable_reads (inj decl);
    Borrow_projection.check_decl (inj decl);
    Ownership_ir.Move_check.check_modes (inj decl);
    Ownership_ir.Move_check.check_decl u (inj decl);
    check_settled u late decl
  end;
  Option.iter
    (fun name ->
      Feedback.msg_notice
        Pp.(str ("Crane: passes on " ^ name ^ ": ") ++ prlist_with_sep (fun () -> str ", ") str (List.rev !steps)) )
    trace;
  resolved decl
