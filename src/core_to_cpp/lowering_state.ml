(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The context lowering Core bodies to CppIR runs in.

    Defines the lowering context ({!t}), handed explicitly to lowering
    ({!Lower_expr} and the [Translation_*] modules it drives), to the
    declaration generators ({!Functions}, {!Instances}, ...) and to
    the C++ driver, and its accessors and brackets.  It sits below every
    lowering module, so that all of them can name it.

    The context is split by how each part composes ({!translation_ctx}):
    {!input}, what a declaration's generator sets before lowering its body
    and lowering only reads; {!lexical}, what holds for the scope being
    lowered, extended on entry and restored on exit; and {!threaded}, the
    counters siblings advance in turn.  What lowering produces for later
    phases is output, collected apart from the context: the helpers it
    lifts ({!collecting_lifted}). *)

module IntMap = Map.Make (Int)

open Base.Common
open Names
open Core_plan.Query

(** What a binder of the lexical environment stands for ({!Core.Lexenv.role}). *)
type binder_role = Core.Lexenv.role =
  | Value
  | Dictionary

(** A binder of the lexical environment ({!Core.Lexenv.binder}). *)
type env_binder = Core.Lexenv.binder = {
  id : Id.t;
  type_ : Core.Type.t;
  role : binder_role;
}

(** What bound the binder a variable read reads. *)
module Binder_kind = struct
  type t =
    | Outer  (** bound outside the region *)
    | Parameter  (** a lambda's parameter *)
    | Let
    | Fix  (** a local fixpoint's function *)
    | Pattern  (** a pattern's, or a record projection's *)
end

(** What decided a binder's C++ type, and so which answer wins when both are
    available: an instantiation a pattern match pinned down is more precise
    than the type the binder was given where it was bound. *)
module Binder_origin = struct
  type t =
    | Binding  (** Assigned at the binding site, from the binder's Core type *)
    | Pattern  (** Pinned down by the scrutinee's instantiation in a branch *)
end

(** A variable read's binder as {!Representation_plan} plans it: whether it
    holds a box, what bound it, and the C++ type it is planned at, where it
    is planned at one. *)
module Planned_read = struct
  type t = {
    boxed : bool;
    kind : Binder_kind.t;
    type_ : Cpp_ir.Lowered.Type.t option;
  }
end

(** Where a regular argument is written, as decided for its call site. *)
type argument_position = {
  index : Core_plan.Param_pos.orig Core_plan.Param_pos.pos;
  param : Core.Type.t option;
  expected : Cpp_ir.Lowered.Type.t option;
  ret : Cpp_ir.Lowered.Type.t option;
  tvar_erased : bool;
  written_by_call : bool;
  deduced_callable : bool;
  expected_subst : Cpp_ir.Lowered.Type.t option;
}

(** Destinations of a saturated call planned at a particular position. *)
type call_arguments = {
  occurrence : Core.Occurrence.t;
  caller_result : Cpp_ir.Lowered.Type.t option;
  destination : Cpp_ir.Lowered.Type.t option;
  operands : (Core.Expr.t * argument_position) list;
}

(** A pattern binder's representation as {!Representation_plan} plans it:
    whether it holds a box.  [bound_boxed] is whether it holds a box at
    the Core type it is bound at, nothing pinned down: how the reuse arm,
    which declares the same fields again, and a record projection in an
    expression declare it.  That answer rests on no other binder. *)
type planned_repr = {
  boxed : bool;
  bound_boxed : bool;
}

(** Mode for ITree effect extraction: sequential erases the tree,
    reified preserves it as [shared_ptr<ITree<R>>] ({!Core_plan.Effects.mode}). *)
type itree_extraction_mode = Core_plan.Effects.mode =
  | Sequential  (** Default: erase [itree E R] to [R]; bind becomes [;] *)
  | Reified     (** Preserve structure: [itree E R] becomes [shared_ptr<ITree<R>>] *)

(** Where generation is ({!input.generating}). *)
and generation_site =
  | In_module of Names.ModPath.t  (** the body of this module *)
  | Outside_modules  (** a pass over the whole unit or program *)

(** What the analysis of the whole program decided that lowering reads
    ({!Driver.Program_facts.analyze_program}), for every unit of the extraction:
    the definitions whose body only throws, which are spelled as
    zero-argument functions ({!Suspension.thunk_reason}), which
    parameters of each function it owns, innermost first, settled across
    calls ({!Core_plan.Ownership.summarize}), and the parameters of a member of a
    recursive group a partner's call passes a closure for
    ({!Callable_params.partner_closure_params}), and the functions whose
    matches may reuse the cell they take apart
    ({!Core_plan.Ownership.reusing_matches}). *)
type program_facts = {
  throwing_values : Core.Ref.Can.Set.t;
  parameter_ownership : bool list Core.Ref.User.Map.t;
  partner_closure_params : int list Core.Ref.User.Map.t;
  reusing_matches : Core.Ref.User.Set.t;
  parameter_access : Core_plan.Access.requirement list Core.Ref.User.Map.t;
      (** what each function does with its parameters, innermost first,
          settled across calls ({!Core_plan.Access.summarize}) *)
  pinned : int Core.Ref.User.Map.t;
      (** the functions named as values, whose parameters keep canonical
          forms but the leading ones every such occurrence supplies
          ({!Core_plan.Access}) *)
  opens : Base.Core_util.Supply.t option;
      (** the frozen program's supply ({!Core_passes.Phase.open_supply}),
          which what lowering mints is drawn from; [None] outside a program *)
}

(** The facts of a program nothing was analysed for: lowering outside an
    extraction's units, or before its program is frozen. *)
let no_program_facts =
  { throwing_values = Core.Ref.Can.Set.empty;
    parameter_ownership = Core.Ref.User.Map.empty;
    partner_closure_params = Core.Ref.User.Map.empty;
    reusing_matches = Core.Ref.User.Set.empty;
    parameter_access = Core.Ref.User.Map.empty;
    pinned = Core.Ref.User.Map.empty;
    opens = None }

(** What analysing and planning the unit being extracted decided that
    lowering reads, set for the extent of the unit
    ({!with_unit_facts}): the projections used as function values, which
    are written as standalone functions, and the effect operations its
    applications are ({!Driver.Program_facts.t}), and the elaborations of the
    unit's calls ({!Core_plan.Elaborate.structure}), [None] until the unit is
    walked; the unit's context ({!Unit_plan.Context}); and what the C++
    backend's passes decided about the unit ({!Unit_plan.Cpp_state.plans}), which
    the declarations generated and rendered after them read. *)
type unit_facts = {
  higher_order_projections : Core.Ref.User.Set.t;
  effects : Core_plan.Effects.t;
  elaborations : Core_plan.Elaborate.t option;
  context : Unit_plan.Context.t;
  plans : Unit_plan.Cpp_state.plans;
}

(** The facts of no unit: lowering outside a unit's extent. *)
let no_unit_facts () =
  { higher_order_projections = Core.Ref.User.Set.empty;
    effects = Core_plan.Effects.empty;
    elaborations = None;
    context = Unit_plan.Context.detached ();
    plans = Unit_plan.Cpp_state.no_plans }

(** What the generator of a declaration says about the body it lowers, set
    before lowering starts and not changed by it: the declaration's head,
    parameters, owner, effect mode and module, and the program's and unit's
    facts.  A declaration emitter sets these and restores them on the way
    out; lowering only reads them.  A field belongs here when every point
    of one body sees the same value: no scope inside the body changes it,
    so a nested lambda or lifted helper reads its enclosing declaration's
    answer. *)
type input = {
  (* The declaration's template head, verbatim: every parameter it declares,
     with the kind it declares it at.  Two questions are answered from it and
     neither can be answered from {!current_type_vars}, which keeps only the
     names and only the Core-indexed ones:

     - whether an occurrence may be written applied, which turns on [typename]
       versus [template <typename> class] (see {!is_current_typename_var});
     - which parameters are the enclosing class instances, which a lifted
       helper must redeclare because the body it lifts spells them (see
       {!current_class_temps}).

     Only the emitters that build the head know it, so a scope that does not
     say leaves this empty and both readers answer negatively.  Input: a
     lifted helper redeclares the head's class instances, so it must see the
     enclosing declaration's head. *)
  current_template_head : Cpp_ir.Lowered.phase Cpp_ir.Template.parameters;
  (** The Core binders of the parameters of the declaration whose body is
     being generated ({!Core.Binder}), which call sites and matches ask a
     variable's type as a parameter of: by binder, since every binder the
     body pushes shifts a parameter's index.  Keying by binder rather than
     index is what lets it stay fixed for the body. *)
  current_parameters : Core.Binder.t list;
  (** The definition whose body is being generated
     ({!Decl_state.begin_body}): what its Core binders are binders of
     ({!Core.Binder}).  [None] outside a body, where {!with_region} plans
     no representation or positions. *)
  body_owner : GlobRef.t option;
  (** Whether that body is a function's, generated as one or as a method, or
     a constant's initialiser, rather than an instance's member's: Loopify
     lowers every local fixpoint of those, and only the tail loops of
     others. *)
  body_all_locals : bool;
  (** The local fixpoint groups, by occurrence, standing in the tail of that
     body where it is suspended whole ({!Core_plan.Closures.suspended_tail}):
     what the value they hand on names runs in the thunk, after the scope has
     ended. *)
  suspended_tail : Core.Occurrence.t list;
  (** ITree extraction mode: controls whether itree types are erased
     ([Sequential]) or preserved as [shared_ptr<ITree<R>>] ([Reified]).  A
     property of the declaration ({!with_itree_mode}). *)
  itree_mode : itree_extraction_mode;
  (** When generating a method body, holds the set of self-references
     (the inductive type(s) this method belongs to). Merged into the ns
     argument of convert_core_type_to_cpp_type so that self-refs inside
     container types (e.g. List<tree>) get shared_ptr wrapping, matching
     the struct definition. Empty outside method bodies. *)
  method_self_ns : Core.Ref.User.Set.t;
  (** Where generation is, as far as which inductives it spells bare goes:
     inside the body of a module, whose planned local inductives
     ({!Core_plan.Scope_plan.local_inductives}) it spells bare, or outside every
     module, where it spells none.  Set where generation enters a module
     ({!generating_in}) or a pass over the whole unit
     ({!generating_outside_modules}); [None] before either, where nothing
     may ask ({!local_inductives_in_scope}).  The plan is asked on each
     read rather than its answer kept here. *)
  generating : generation_site option;
  (** What the analysis of the whole program decided ({!program_facts}),
     set for the extent of the extraction's units
     ({!with_program_facts}). *)
  program : program_facts;
  (** What analysing and planning the unit decided ({!unit_facts}), set for
     the extent of the unit ({!with_unit_facts}). *)
  unit : unit_facts;
  finished_program : Cpp_passes.Unit_program.t option;
}

(** What holds for the scope being lowered: the binders in scope and their
    types, the type variables and return type of the innermost function,
    and the plans of the region it is in.  Lowering extends it on entering
    a scope and restores it on leaving ({!with_field}, {!with_scope}), so a
    sibling never sees what a scope set.  A field belongs here when a scope
    nested in the body (a lambda, a let, a branch, a lifted helper) may give
    it another value that must not outlive the scope. *)
type lexical = {
  (* Template type variables for the function currently being translated:
      lexical because a lifted helper or polymorphic lambda has its own. *)
  current_type_vars : Id.t list;
  (** The head of the lifted let-bound lambda being lowered, with the number
      its variables were minted past ({!Core_passes.Local_types}): a
      let-bound lambda inside it had its variables minted with the
      enclosing one's, past that number, and the head names them.  Read only
      while {!current_type_vars} is that head, physically: a scope with a
      head of its own numbers its variables otherwise. *)
  lifted_let_head : (Id.t list * int) option;
  (** The values returned so far in the body a join is decided for
      ({!with_returns}), each with the type lowering synthesised for it;
      [None] outside such a body.  Lexical: a nested body that decides its
      own join collects its own. *)
  returned : (Cpp_ir.Lowered.Expr.t * Cpp_ir.Lowered.Value_type.t) list ref option;
  (** De Bruijn environment: each variable's binder, with its Core type and
     role.  Extended by every binder a scope introduces. *)
  env_types : Core.Lexenv.t;
  (** The C++ type of {e every} binder in scope, by de Bruijn index, paired
      with what decided it.

      A binder is typed once, where it is bound ({!Binder_origin.Binding}, written by
      [push_binders]); a pattern match that pins a field down more precisely
      than its definition-site type says -- matching [SigT<Tag,
      std::function<any(any)>>] records [Function (\[Any\], Any)] for the
      function field -- overrides it ({!Binder_origin.Pattern}, written by
      [populate_erased_field_env]).  Whether a binder is boxed is read off
      this map rather than tracked beside it, so the two answers cannot drift
      apart.

      Shifted by {!push_env_types} and cleared by {!reset_env_types}. *)
  cpp_binder_types : (Cpp_ir.Lowered.Type.t * Binder_origin.t) IntMap.t;
  (** The C++ types a declaration's head declares its innermost parameters
     at, innermost first, beside the depth of the binder stack they were
     pushed at: what a region generated directly in that scope plans those
     binders at ({!Representation_plan.region}).  [None] where the head
     declares none beyond the conversion of their Core types.  Lexical
     because it is tied to a depth of [env_types], and is cleared with it
     ({!reset_env_types}). *)
  declared_outer : (int * Cpp_ir.Lowered.Type.t option list) option;
  (** Maps promoted record fields to their C++ qualified types.
     Example: [m_carrier] maps to [Member (Variable _tcI0, m_carrier)]
     (prints as: [typename _tcI0::m_carrier]).
     Set ({!with_promoted_var_map}) when generating template functions and
     instances with typeclass parameters. Used by
     {!Types.cpp_ir_of_core_type} to resolve [Promoted_member]
     markers.  Lexical: each such function or instance binds its own class
     parameters. *)
  promoted_var_map : (Id.t * Cpp_ir.Lowered.Type.t) list;
  (** The function's own type variables, by Core index, that stand for an
      associated type of a class instance ([M A] read as
      [typename _tcI0::M]): {!Decl_state.hkt_tvar_resolutions_of_type}.  The
      body is rewritten with them once lowered; until then a type lowering
      synthesises still names the variable, and reads it through these
      ({!Coerce.aliases_in}).  Lexical: each function has its own. *)
  hkt_resolutions : (int * Cpp_ir.Lowered.Type.t) list;
  (** When true, we are inside a constructor expression (module-level static
     initializer). Promoted type vars that can't be resolved via
     [promoted_var_map] fall back to [Any] ([std::any]) instead of keeping
     [Promoted_member] markers, because module-level aliases apply. *)
  in_constructor_expr : bool;
  (** The template parameter of the polymorphic function object being
     generated, if any.  Inside such a lambda every erased type denotes that
     one parameter -- it is the type the rank-2 binder quantified over -- so a
     producer with nothing else to say about a type argument says the carrier
     instead of [std::any].  See {!Rank2}. *)
  rank2_carrier : Id.t option;
  (** The template parameters of the generic lambdas being generated around
     the point being generated, innermost first: the
     {!Core.Type.Skolem}s in scope.  Lexical: a type abstraction's variable
     is in scope in its body. *)
  quantified : Id.t list;
  (** The local fixpoints, by occurrence, whose members are being generated
     as helpers lifted out of that body, around the point being generated:
     a helper's machine may adopt a fixpoint in its flow, a local
     fixpoint's lambda never does. *)
  lifted_fixpoints : Core.Occurrence.t list;
  (** Which binders the region being generated owns where each is read, and
     which reads are last uses where their value may be taken
     ({!Ownership_ir.Region}).  Set where the region's body is generated
     ({!with_region}), and emptied where a body or a closure begins. *)
  move_plan : Ownership_ir.Region.t;
  (** Whether each pattern binder of the region being generated holds a box,
     as {!Representation_plan} plans it from the region's Core body: by Core
     site and field.  Set beside {!move_plan} ({!with_region}) in a body;
     under [CRANE_CHECK_IR] translation checks it against the binder's
     recorded C++ type. *)
  representation : (Core.Binder.site * int * planned_repr) list;
  (** Whether the binder each variable read of the region reads holds a box,
     as {!Representation_plan} plans it: by the read's occurrence.  Set
     beside {!representation}; the only answer lowering reads
     ({!Binders.read_is_boxed}). *)
  planned_reads : (Core.Occurrence.t * Planned_read.t) list;
  (** The C++ type the position each coercion of the region fills is
     generated against, as {!Position_plan} plans it: by the coercion's
     occurrence, a region nested in another first.  Set beside
     {!planned_reads}. *)
  planned_positions : (Core.Occurrence.t * Cpp_ir.Lowered.Type.t option) list;
  (** Regular operands of direct calls for which the position walk chooses
     every destination. A nested region's entries come first. *)
  planned_calls : call_arguments list;
  (** Perceus reuse: inside a [use_count() == 1]-guarded reuse arm of a
     match, the token [tok] (the moved, uniquely-owned storage the
     match frees) the constructions the arm's plan names
     ({!Ownership_ir.Region.allocation}) are built in, as [<ctor>__reuse(tok, ...)]
     instead of the normal factory.  The plan names at most one on any path,
     so nothing here tracks whether it has been taken. *)
  reuse_token : Cpp_ir.Lowered.Expr.t option;
}

(** What lowering accumulates across siblings within a body: the counters
    fresh names are numbered by.  One generation advances them and the next
    reads the advanced value.  A body starts them at zero
    ({!Decl_state.begin_body}), and so does a closure's body, which is
    generated as one ({!with_escape_analysis}); a
    {!with_scope} bracket puts them back, as it puts back the whole
    context.  A field belongs here when siblings must see each other's
    effect on it: a name minted in one branch must not be minted again in
    the next, which a lexical restore would allow. *)
type threaded = {
  (* Counter for generating unique match scrutinee variable names
     ([_mp0], [_mp1], ...). Reset at function boundaries. *)
  match_param_counter : int;
  (** Counter for generating unique scrutinee cache variable names
     ({!Base.Common.scrutinee_cache_id}) for a custom match whose template reads
     its scrutinee more than once. Reset at function boundaries. *)
  cs_counter : int;
}

(** The translation context, by role.  What lowering produces for later
    phases is not part of it: the helpers it lifts go to the generation
    collecting them ({cx.lifted}), whatever scope lifted them. *)
type translation_ctx = {
  input : input;  (** fixed for a body *)
  lexical : lexical;  (** extended per scope, restored on exit *)
  threaded : threaded;  (** advanced by siblings in turn *)
}

(** The lowering context of one extraction, which everything that lowers is
    handed: the translation context, and the helpers lifted so far out of
    the bodies the innermost {!collecting_lifted} is generating, newest
    first, [None] outside every one.

    The translation context is immutable and the mutability lives in the one
    field [ctx], so saving and restoring it around a subtree is total: [let
    saved = cx.ctx in ... ; cx.ctx <- saved] cannot forget a field, whatever
    fields are added later.  The lifted helpers are not part of it: a helper
    belongs to the generation it was lifted in, whatever scope inside that
    generation lifted it, so no scope restores them. *)
type t = {
  mutable ctx : translation_ctx;
  mutable lifted : Cpp_ir.Lowered.Decl.t list option;
  mutable entry_point : Cpp_passes.Unit_program.entry_point option ref option;
  pp_cpp_type : Unit_plan.Context.t -> Unit_plan.Cpp_state.plans -> bool -> Names.Id.t list -> Cpp_ir.Resolved.Type.t -> Pp.t;
      (** The printer's spelling of a finished type ({!Emit.Print.pp_cpp_type}),
          for a [CRANE_CHECK_IR] report to quote.  The printer comes after
          lowering, so the driver hands it in when it creates the context. *)
}

(** The context of an extraction nothing has been lowered in yet: every
    field at the value no declaration, unit or program has set. *)
let create ~pp_cpp_type () =
  { pp_cpp_type;
    ctx =
    { input =
        { current_template_head = [];
          current_parameters = [];
          body_owner = None;
          body_all_locals = false;
          suspended_tail = [];
          itree_mode = Sequential;
          method_self_ns = Core.Ref.User.Set.empty;
          generating = None;
          program = no_program_facts;
          unit = no_unit_facts ();
          finished_program = None };
      lexical =
        { current_type_vars = [];
          lifted_let_head = None;
          returned = None;
          env_types = Core.Lexenv.empty;
          cpp_binder_types = IntMap.empty;
          declared_outer = None;
          promoted_var_map = [];
          hkt_resolutions = [];
          in_constructor_expr = false;
          rank2_carrier = None;
          quantified = [];
          lifted_fixpoints = [];
          move_plan = Ownership_ir.Region.empty;
          representation = [];
          planned_reads = [];
          planned_positions = [];
          planned_calls = [];
          reuse_token = None };
      threaded = {match_param_counter = 0; cs_counter = 0} };
    lifted = None;
    entry_point = None }

(** Collect the entry-point request of one generation walk. Bodies generated
    for planning or checks outside that walk do not contribute to its result. *)
let collecting_entry_point cx f =
  let saved = cx.entry_point in
  let entry_point = ref None in
  cx.entry_point <- Some entry_point;
  Fun.protect ~finally:(fun () -> cx.entry_point <- saved) (fun () ->
    let value = f () in
    (value, !entry_point))

let record_entry_point cx request =
  Option.iter (fun entry_point -> entry_point := Some request) cx.entry_point

(** Update the input part of the context with [f]. *)
let set_input cx f = cx.ctx <- { cx.ctx with input = f cx.ctx.input }

(** Update the lexical part of the context with [f]; nothing restores it. *)
let set_lexical cx f = cx.ctx <- { cx.ctx with lexical = f cx.ctx.lexical }

(** Update the threaded part of the context with [f]. *)
let set_threaded cx f = cx.ctx <- { cx.ctx with threaded = f cx.ctx.threaded }

(** [with_field get set v f] runs [f] with one context field set to [v], and
    puts the enclosing value back on the way out however [f] leaves --
    returning or raising.

    Only the one field is restored, deliberately: the effects [f] means to
    have on the rest of the context (a counter advanced, a reuse token
    consumed) must survive, so saving and restoring the whole record would be
    wrong here even though it is right at a declaration boundary.

    Every dynamic-extent field gets a [with_*] built from this, so that no
    caller writes the save/set/restore by hand -- an omitted restore does not
    fail, it silently leaks the setting into whatever is translated next. *)
let with_field cx get set v f =
  let saved = get cx.ctx in
  set v;
  Fun.protect ~finally:(fun () -> set saved) f

(** Accessors for {!lexical.current_type_vars}: the template type
    variables in scope for the function currently being translated.

    Reach for {!with_type_vars} first.  These two are for the few scopes whose
    extent is not a lexical one -- opened partway through a declaration
    emitter and closed at each of its exits. *)
let set_current_type_vars cx (tvars : Id.t list) =
  set_lexical cx (fun l -> { l with current_type_vars = tvars })

(** The template type variables in scope ({!lexical.current_type_vars}). *)
let get_current_type_vars cx = cx.ctx.lexical.current_type_vars

(** Empty {!lexical.current_type_vars}. *)
let clear_current_type_vars cx = set_lexical cx (fun l -> { l with current_type_vars = [] })

(** Accessors for {!input.current_template_head}.  Set only by an
    emitter that has just built the declaration's template head, and restored
    by it on the way out; every other scope leaves the enclosing answer
    standing rather than guessing at one.  The readers below derive their
    answers from it rather than each keeping a list of their own. *)
let set_current_template_head cx (head : Cpp_ir.Lowered.phase Cpp_ir.Template.parameters) =
  set_input cx (fun i -> { i with current_template_head = head })

(** The current declaration's template head ({!input.current_template_head}). *)
let get_current_template_head cx = cx.ctx.input.current_template_head

(** Whether the head declares [id] as a plain [typename], so that an applied
    occurrence of it cannot be written. *)
let is_current_typename_var cx (id : Id.t) =
  List.exists
    (fun (tt, i) ->
      Id.equal id i
      && match (tt : _ Cpp_ir.Template.Parameter_kind.t) with Typename | Typename_default _ -> true | _ -> false )
    cx.ctx.input.current_template_head

(** The head's concept-constrained parameters: the class instances the
    declaration is written against.  A helper lifted out of its body spells
    them, so it has to declare them too. *)
let current_class_temps cx =
  List.filter
    (fun (tt, _) -> match (tt : _ Cpp_ir.Template.Parameter_kind.t) with Concept _ -> true | _ -> false)
    cx.ctx.input.current_template_head

(** Every type name the current declaration's head puts in scope: its
    Core-indexed type variables and the class instances it is written against.
    A resolved class field names the latter -- [typename StateV<_tcI0>::state]
    -- and is as much this scope's as [T1] is. *)
let current_scope_type_names cx =
  cx.ctx.lexical.current_type_vars @ List.map snd (current_class_temps cx) @ cx.ctx.lexical.quantified

(** The associated types the function's own type variables stand for
    ({!lexical.hkt_resolutions}). *)
let hkt_resolutions cx = cx.ctx.lexical.hkt_resolutions

(** [f] with [r] as {!lexical.hkt_resolutions}. *)
let with_hkt_resolutions cx r f =
  with_field cx (fun c -> c.lexical.hkt_resolutions) (fun v -> set_lexical cx (fun l -> {l with hkt_resolutions = v})) r f

(** [with_type_vars tvars f] runs [f] with [tvars] as the type-variable scope,
    and puts the enclosing scope back on the way out however [f] leaves --
    returning or raising.

    Prefer this to a hand-written save/set/restore wherever the scope's extent
    is a lexical one.  Everything that converts a type reads the scope off
    the context (see {!Types.cpp_of_core}), so a restore that a path skips
    does not fail: the next conversion quietly numbers its type variables
    against the wrong function. *)
let with_type_vars cx (tvars : Id.t list) (f : unit -> 'a) : 'a =
  with_field cx (fun c -> c.lexical.current_type_vars) (set_current_type_vars cx) tvars f

(** [with_type_vars cx head f] for the lifted let-bound lambda whose
    variables were minted past [minted_past] ({!lexical.lifted_let_head}). *)
let with_lifted_let_head cx (head : Id.t list) ~minted_past (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.lexical.lifted_let_head)
    (fun v -> set_lexical cx (fun l -> {l with lifted_let_head = v}))
    (Some (head, minted_past))
    (fun () -> with_type_vars cx head f)

(** [with_returns f] runs [f] collecting the values returned in the body it
    lowers ({!record_return}), and gives them back with its result: what a
    lambda whose return type C++ would deduce joins its returns over. *)
let with_returns cx (f : unit -> 'a) : 'a * (Cpp_ir.Lowered.Expr.t * Cpp_ir.Lowered.Value_type.t) list =
  let outer = cx.ctx.lexical.returned and seen = ref [] in
  let r =
    with_field cx (fun c -> c.lexical.returned) (fun t -> set_lexical cx (fun l -> { l with returned = t })) (Some seen) f
  in
  (* The enclosing body sees them too: an immediately invoked lambda
     inlined there returns them as its own ({!Destination.finish_inlined}). *)
  Option.iter (fun o -> o := !seen @ !o) outer;
  (r, !seen)

(** Record that [e], of type [ty], is returned by the body being lowered. *)
let record_return cx (e : Cpp_ir.Lowered.Expr.t) (ty : Cpp_ir.Lowered.Value_type.t) =
  match cx.ctx.lexical.returned with Some seen -> seen := (e, ty) :: !seen | None -> ()

(** [after], a rewrite of the statements [before] that returns the same
    values in the same places, rebuilt where it changed them -- a local read
    under another name: each value rebuilt is recorded at the type its
    original was returned at ({!record_return}), which renaming does not
    change. *)
let carry_returns cx ~(before : Cpp_ir.Lowered.Stmt.t list) ~(after : Cpp_ir.Lowered.Stmt.t list) =
  match cx.ctx.lexical.returned with
  | None -> ()
  | Some seen ->
    (* The values returned at the statements' own level, in order. *)
    let returns stmts =
      let rec stmt acc (s : Cpp_ir.Lowered.Stmt.t) =
        match s with
        | Return (Some e) -> e :: acc
        | _ ->
          let acc = ref acc in
          Cpp_ir.Subterms.stmt ~expr:(fun _ -> ()) ~stmts:(List.iter (fun s -> acc := stmt !acc s)) s;
          !acc
      in
      List.rev (List.fold_left stmt [] stmts)
    in
    let b = returns before and a = returns after in
    if List.compare_lengths b a = 0 then
      List.iter2
        (fun e e' ->
          if e != e' then
            match List.find_map (fun (x, ty) -> if x == e then Some ty else None) !seen with
            | Some ty -> seen := (e', ty) :: !seen
            | None -> ())
        b a

(** The type [e] was recorded at where it was returned ({!record_return}),
    the node itself, not an equal one. *)
let returned_type cx (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Value_type.t option =
  match cx.ctx.lexical.returned with
  | Some seen -> List.find_map (fun (e', ty) -> if e' == e then Some ty else None) !seen
  | None -> None

(** [with_parameters bs f] runs [f] with [bs] as the binders of the
    declaration's parameters ({!input.current_parameters}). *)
let with_parameters cx (bs : Core.Binder.t list) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.input.current_parameters)
    (fun bs -> set_input cx (fun i -> { i with current_parameters = bs }))
    bs f

(** [with_method_self_ns ns f] runs [f] with [ns] as the inductives whose
    methods are being generated, so self-references inside container types get
    the same [shared_ptr] wrapping as in the struct definition. *)
let with_method_self_ns cx (ns : Core.Ref.User.Set.t) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.input.method_self_ns)
    (fun ns -> set_input cx (fun i -> { i with method_self_ns = ns }))
    ns f

(** [with_program_facts facts f] runs [f] lowering the units of a program
    analysed for [facts] ({!input.program}). *)
let with_program_facts cx (facts : program_facts) (f : unit -> 'a) : 'a =
  with_field cx (fun c -> c.input.program) (fun p -> set_input cx (fun i -> { i with program = p })) facts f

(** The supply lowering draws the open annotations it mints from: the
    program's ({!program_facts}).  An anomaly outside a program. *)
let open_supply cx =
  match cx.ctx.input.program.opens with
  | Some s -> s
  | None -> CErrors.anomaly (Pp.str "Crane: an open annotation was minted outside a frozen program.")

(** [with_unit_facts facts f] runs [f] lowering a unit analysed and
    planned for [facts] ({!input.unit}). *)
let with_unit_facts cx (facts : unit_facts) (f : unit -> 'a) : 'a =
  with_field cx (fun c -> c.input.unit) (fun u -> set_input cx (fun i -> { i with unit = u })) facts f

(** The facts of the unit being lowered ({!input.unit}). *)
let unit_facts cx = cx.ctx.input.unit

(** Bind the context and call elaborations of the same planned unit. *)
let with_generation_plan cx plan f =
  with_unit_facts cx
    { (unit_facts cx) with
      context = Unit_plan.Context.planned_context plan;
      elaborations = Some (Unit_plan.Context.planned_elaborations plan) }
    f

(** Supply the finished declarations for an assembly or regeneration walk. *)
let with_finished_program cx program f =
  with_field cx (fun c -> c.input.finished_program)
    (fun finished_program -> set_input cx (fun i -> {i with finished_program}))
    (Some program) f

let finished_program cx =
  match cx.ctx.input.finished_program with
  | Some program -> program
  | None -> CErrors.anomaly Pp.(str "Crane: a declaration lookup needs a finished unit program.")

(** Whether the unit uses the projection [r] as a function value, which is
    then written as a standalone function ({!unit_facts}). *)
let is_higher_order_projection cx r = Core.Ref.User.Set.mem r cx.ctx.input.unit.higher_order_projections

(** The elaborations of the unit's calls ({!unit_facts}): [None] until the
    unit is walked. *)
let elaborations cx = cx.ctx.input.unit.elaborations

(** The context of the unit being lowered ({!unit_facts}). *)
let unit_context cx = cx.ctx.input.unit.context

(** What the C++ backend's passes decided about the unit being lowered
    ({!unit_facts}). *)
let plans cx = cx.ctx.input.unit.plans

(** Whether the unit being lowered counts references non-atomically
    ({!Unit_plan.Context.non_atomic_rc}). *)
let non_atomic_rc cx = Unit_plan.Context.non_atomic_rc (unit_context cx)

(** The slot a factory's field holding the inductive itself takes, under the
    unit's pointer: [crane::child_slot] over [crane::rc], or
    [crane::shared_child_slot] over the standard flavor's [std::shared_ptr]
    -- a value boxed, or the cell of a field read out of a matched value
    shared.  [None] under BDE's pointer and the counting one. *)
type child_slots = Rc_child_slots | Shared_child_slots

let child_slots cx =
  let u = unit_context cx in
  if Unit_plan.Context.non_atomic_rc u then Some Rc_child_slots
  else if (not (Unit_plan.Context.count_rc u)) && String.equal (Base.Table.std_lib ()) "std" then
    Some Shared_child_slots
  else None

(** The callable plans of the unit being lowered ({!Unit_plan.Context.t.callables}). *)
let callables cx = (unit_context cx).callables

(** [callee_core_type r] -- the Core type of the callable [r] as the unit's plan
    of it records it ({!Core_plan.Callable_abi.core_type}): the signature call
    translation rebuilds a C++ head from.  While the plans are being made a
    global has none, and is read off the table; under [CRANE_CHECK_IR] a
    planned one is held to the table, and emission finding none is a
    violation. *)
let callee_core_type cx (r : GlobRef.t) : Core.Type.t option =
  match Core_plan.Callable_abi.planned_core_type (callables cx) r with
  | Some planned ->
    if Base.Probe.checking () then begin
      let live = find_type_opt r in
      let agrees =
        match (planned, live) with
        | Some a, Some b -> a == b || Base.Core_util.eq_core_type a b
        | None, None -> true
        | _ -> false
      in
      Base.Probe.hit "callee-ml-type" (fun () -> if agrees then "planned agree" else "planned disagree");
      if not agrees then
        Base.Probe.violation "callee signature"
          Pp.(str "the plan of " ++ GlobRef.print r ++ str " records an ML type the table does not have")
    end;
    planned
  | None ->
    let emitting = match Base.Common.get_phase () with Base.Common.Emit -> true | Base.Common.Plan -> false in
    Base.Probe.hit "callee-ml-type"
      (fun () -> (if emitting then "unplanned emit " else "unplanned plan ") ^ Pp.string_of_ppcmds (GlobRef.print r));
    if emitting && Option.has_some (find_type_opt r) then
      Base.Probe.violation "callee signature"
        Pp.(str "emission reads the signature of " ++ GlobRef.print r ++ str ", which no plan covers");
    find_type_opt r

(** {!callee_core_type}, raising [Not_found] where there is none. *)
let callee_core_type_exn cx r = match callee_core_type cx r with Some t -> t | None -> raise Not_found

(** Whether the analysis of the program found that the body of the
    definition [r] only throws ({!program_facts}). *)
let is_throwing_value cx r = Core.Ref.Can.Set.mem r cx.ctx.input.program.throwing_values

(** Whether a match in the body being generated may reuse the cell it takes
    apart: Loopify leaves the body's matches alone, the declaration not
    being loopified ({!Base.Table.reuse_loopify_ok}) or holding no recursion
    to loopify ({!program_facts}). *)
let matches_reuse cx =
  Base.Table.reuse_loopify_ok ()
  || match cx.ctx.input.body_owner with
     | Some r -> Core.Ref.User.Set.mem r cx.ctx.input.program.reusing_matches
     | None -> false

(** The ownership of the global [r]'s parameters, innermost first, settled
    across calls ({!program_facts}): [None] for one the analysis did not
    settle. *)
let settled_ownership cx r = Core.Ref.User.Map.find_opt r cx.ctx.input.program.parameter_ownership

(** The access summary of the function [r], as its callers read it
    ({!Core_plan.Access.exported}). *)
let settled_access cx r =
  Option.map
    (Core_plan.Access.exported ~pinned:cx.ctx.input.program.pinned r)
    (Core.Ref.User.Map.find_opt r cx.ctx.input.program.parameter_access)

(** The access summary of the function [r], as its own parameters are
    planned from it: not capped where [r] is pinned. *)
let own_access cx r = Core.Ref.User.Map.find_opt r cx.ctx.input.program.parameter_access

(** Whether the function [r] is named as a value, so its parameters keep
    canonical forms. *)
let is_pinned cx r = Core.Ref.User.Map.mem r cx.ctx.input.program.pinned

(** How many of [r]'s leading parameters every occurrence of [r] as a
    value supplies, so that they are passed as any call passes them: all
    where [r] is not pinned. *)
let supplied_parameters cx r =
  match Core.Ref.User.Map.find_opt r cx.ctx.input.program.pinned with Some k -> k | None -> max_int

(** [generating_at site f] runs [f] with generation at [site]
    ({!input.generating}); the entries below are the only callers. *)
let generating_at cx (site : generation_site) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.input.generating)
    (fun g -> set_input cx (fun i -> { i with generating = g }))
    (Some site) f

(** [generating_in mp f] runs [f] generating an element of the body of the
    module [mp], whose planned local inductives it spells bare. *)
let generating_in cx (mp : ModPath.t) (f : unit -> 'a) : 'a =
  match Core_plan.Scope_plan.local_inductives (unit_context cx).scopes mp with
  | Some _ -> generating_at cx (In_module mp) f
  | None ->
    CErrors.anomaly
      Pp.(str "Crane: the body of the module " ++ str (ModPath.to_string mp) ++ str " has no planned local inductives.")

(** [generating_outside_modules f] runs [f] generating outside the body of
    every module, where no inductive is spelled bare: a pass over the whole
    unit or program that asks what a type converts to, not how a module
    writes it. *)
let generating_outside_modules cx (f : unit -> 'a) : 'a = generating_at cx Outside_modules f

(** The inductives spelled bare where generation is: the planned ones of the
    module it entered ({!generating_in}), none outside every module
    ({!generating_outside_modules}).  Generation that entered neither has no
    answer. *)
let local_inductives_in_scope cx =
  match cx.ctx.input.generating with
  | Some (In_module mp) -> (
    match Core_plan.Scope_plan.local_inductives (unit_context cx).scopes mp with
    | Some local -> local
    | None ->
      CErrors.anomaly
        Pp.(str "Crane: the body of the module " ++ str (ModPath.to_string mp)
            ++ str " has no planned local inductives.") )
  | Some Outside_modules -> []
  | None -> CErrors.anomaly Pp.(str "Crane: generation asked which inductives it spells bare outside every entry.")

(** Whether generation spells the inductive [r] bare, unqualified by its
    namespace ({!local_inductives_in_scope}). *)
let spells_bare cx r = List.exists (GlobRef.CanOrd.equal r) (local_inductives_in_scope cx)

(** The type of the inductive [r] at [args] as generation spells it: bare
    where it is local, qualified by its namespace elsewhere. *)
let inductive_type cx r args es : Cpp_ir.Lowered.Type.t =
  let t : Cpp_ir.Lowered.Type.t = Entity_application (r, args, es) in
  if spells_bare cx r then t else In_namespace (r, t)

(** [with_lifted_fixpoint occurrence f] runs [f] generating the members of
    the local fixpoint at [occurrence] as lifted helpers
    ({!lexical.lifted_fixpoints}). *)
let with_lifted_fixpoint cx (occurrence : Core.Occurrence.t) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.lexical.lifted_fixpoints)
    (fun os -> set_lexical cx (fun l -> { l with lifted_fixpoints = os }))
    (occurrence :: cx.ctx.lexical.lifted_fixpoints)
    f

(** [with_promoted_var_map m f] runs [f] with [m] as the resolution for the
    promoted type variables in scope -- see {!lexical.promoted_var_map}. *)
let with_promoted_var_map cx (m : (Id.t * Cpp_ir.Lowered.Type.t) list) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.lexical.promoted_var_map)
    (fun m -> set_lexical cx (fun l -> { l with promoted_var_map = m }))
    m f

(** [with_in_constructor_expr b f] runs [f] with
    {!lexical.in_constructor_expr} set to [b]. *)
let with_in_constructor_expr cx (b : bool) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.lexical.in_constructor_expr)
    (fun b -> set_lexical cx (fun l -> { l with in_constructor_expr = b }))
    b f

(** [with_rank2_carrier x f] runs [f] with [x] as the carrier of the
    polymorphic function object being generated -- see {!Rank2}.  The extent
    is the lambda's body, so it has to be put back when that body is done. *)
let with_rank2_carrier cx (x : Id.t option) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.lexical.rank2_carrier)
    (fun x -> set_lexical cx (fun l -> { l with rank2_carrier = x }))
    x f

(** The carrier of the polymorphic function object being generated, if any. *)
let get_rank2_carrier cx = cx.ctx.lexical.rank2_carrier

(** [with_quantified cx x f] runs [f] in the body of a generic lambda whose
    template parameter [x] the innermost type abstraction's variable is
    ({!lexical.quantified}). *)
let with_quantified cx (x : Id.t) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.lexical.quantified)
    (fun q -> set_lexical cx (fun l -> { l with quantified = q }))
    (x :: cx.ctx.lexical.quantified)
    f

(** [with_itree_mode m f] runs [f] extracting itree-typed terms in mode [m].
    The mode is a property of the declaration being generated, so it has to be
    put back when that declaration is done. *)
let with_itree_mode cx (m : itree_extraction_mode) (f : unit -> 'a) : 'a =
  with_field cx
    (fun c -> c.input.itree_mode)
    (fun m -> set_input cx (fun i -> { i with itree_mode = m }))
    m f

(** {!Representation_plan.region}, which is translation's to name: it reads
    types the way translation converts them. *)
let plan_representation :
    (t ->
    ret:Cpp_ir.Lowered.Type.t option ->
    Core.Expr.t ->
    (Core.Binder.site * int * planned_repr) list * (Core.Occurrence.t * Planned_read.t) list)
    ref =
  ref (fun _ ~ret:_ _ -> ([], []))

(** {!Position_plan.region}, which is translation's to name, for the same
    reason as {!plan_representation}. *)
let plan_positions :
    (t -> ret:Cpp_ir.Lowered.Type.t option -> outer:Core.Lexenv.t -> reads:(Core.Occurrence.t * Planned_read.t) list -> Core.Expr.t ->
      (Core.Occurrence.t * Cpp_ir.Lowered.Type.t option) list * call_arguments list)
    ref =
  ref (fun _ ~ret:_ ~outer:_ ~reads:_ _ -> ([], []))

(** [with_region ~owned ~copied ~resumes body f] runs [f], which generates
    [body] as one C++ body owning the variables at the de Bruijn indices
    [owned], its closures owning their copy of those at [copied], lowered as
    a machine resuming at [resumes], if any -- [certain]ly, or perhaps --
    with the moves planned over [body] ({!Ownership_ir.Region.region}), those
    into the frames entering the machine's entries recorded
    ({!Ownership_ir.Region.Entry_moves}). *)
let with_region cx ~(ret : Cpp_ir.Lowered.Type.t option) ?(owned = []) ?(copied = []) ?resumes ?certain (body : Core.Expr.t) (f : unit -> 'a) : 'a =
  let outer = Core.Lexenv.type_opt cx.ctx.lexical.env_types in
  let p =
    Ownership_ir.Region.region ~owned ~copied ~outer ?resumes ?certain ~effects:cx.ctx.input.unit.effects
      ~n_outer:(List.length cx.ctx.lexical.current_type_vars) body
  in
  let p = Ownership_ir.Region.within ~enclosing:cx.ctx.lexical.move_plan p in
  (* The frames a machine enters its entries by are planned with it. *)
  Ownership_ir.Region.Entry_moves.record_plan p;
  (* A region inside another of the same body -- a lambda's -- was walked
     with it, at the binders outside it as the enclosing walk planned them;
     planning it again from its own scope would read those at the types they
     are bound at, not the ones their matches pinned down.  Its plan only adds
     what the enclosing one has no answer for. *)
  let representation, reads, positions, calls =
    match cx.ctx.input.body_owner with
    | Some _ ->
      (* The region returns at the enclosing function's result type. *)
      let binders, reads = !plan_representation cx ~ret body in
      (* A nested region's positions are planned at its own return type,
         which the enclosing walk does not know; they come first. *)
      let reads = cx.ctx.lexical.planned_reads @ reads in
      let positions, calls = !plan_positions cx ~ret ~outer:cx.ctx.lexical.env_types ~reads body in
      (cx.ctx.lexical.representation @ binders, reads, positions @ cx.ctx.lexical.planned_positions,
       calls @ cx.ctx.lexical.planned_calls)
    | None -> ([], [], [], [])
  in
  with_field cx
    (fun c -> (c.lexical.representation, c.lexical.planned_reads, c.lexical.planned_positions, c.lexical.planned_calls))
    (fun (r, rd, ps, cs) ->
      set_lexical cx (fun l -> { l with representation = r; planned_reads = rd; planned_positions = ps; planned_calls = cs }))
    (representation, reads, positions, calls)
  @@ fun () -> with_field cx (fun c -> c.lexical.move_plan) (fun p -> set_lexical cx (fun l -> { l with
    move_plan = p })) p f

(** [with_plan p f] runs [f] with the moves planned by [p], an alternative
    plan of the region being generated ({!Ownership_ir.Region.reuse_arm}). *)
let with_plan cx (p : Ownership_ir.Region.t) (f : unit -> 'a) : 'a =
  with_field cx (fun c -> c.lexical.move_plan) (fun p -> set_lexical cx (fun l -> { l with move_plan = p })) p f

(** Whether the construction [e] takes the reuse token. *)
let takes_reuse_token cx e =
  Option.has_some cx.ctx.lexical.reuse_token && Ownership_ir.Region.allocation cx.ctx.lexical.move_plan e = Reuse

(** [with_reuse_token tok f] runs [f] with [tok] as the Perceus reuse token
    of the arm it generates. *)
let with_reuse_token cx (tok : Cpp_ir.Lowered.Expr.t option) (f : unit -> 'a) : 'a
    =
  with_field cx
    (fun c -> c.lexical.reuse_token)
    (fun t -> set_lexical cx (fun l -> { l with reuse_token = t }))
    tok f

(** Set {!input.current_parameters}. *)
let set_current_parameters cx (bs : Core.Binder.t list) =
  set_input cx (fun i -> { i with current_parameters = bs })

(** Lift a declaration out of the body being generated, to the generation
    collecting its helpers ({!collecting_lifted}).

    A helper's identity is the declaration it comes out of and the binder it
    was bound to there ({!Base.Lifted}), so a generation lifting one identity
    twice lifts one helper and keeps the first.  That is sound only where
    both are the same declaration, which [CRANE_CHECK_IR] holds it to. *)
let add_lifted_decl cx (d : Cpp_ir.Lowered.Decl.t) =
  match cx.lifted with
  | None ->
    CErrors.anomaly
      Pp.(str "Crane: a helper was lifted outside every generation that places one.")
  | Some ds -> (
    let same_helper d' =
      match (Cpp_ir.Globrefs.declared d, Cpp_ir.Globrefs.declared d') with
      | Some r, Some r' -> globref_equal r r'
      | _ -> false
    in
    match List.find_opt same_helper ds with
    | None -> cx.lifted <- Some (d :: ds)
    | Some d' ->
      if compare d d' <> 0 then
        Base.Probe.violation "lifted helpers"
          Pp.(
            str "one generation lifted two different helpers as "
            ++ Option.cata GlobRef.print (mt ()) (Cpp_ir.Globrefs.declared d)) )

(** [collecting_lifted f] runs [f] and returns, with its result, the helpers
    lifted out of the bodies it generated, in the order they were lifted: a
    generation's helpers are part of what it generates, for whoever records
    the generation to place. *)
let collecting_lifted cx f =
  let outer = cx.lifted in
  cx.lifted <- Some [];
  Fun.protect
    ~finally:(fun () -> cx.lifted <- outer)
    (fun () ->
      let v = f () in
      (v, List.rev (Option.default [] cx.lifted)) )

(** [relift ds] lifts [ds] again, to the generation collecting the current
    body's helpers: a generation that takes another's output takes the
    helpers lifted out of it along with it. *)
let relift cx ds = List.iter (add_lifted_decl cx) ds

(** Run [f] with the whole translation scope restored afterwards, however [f]
    leaves -- returning or raising.

    This is the bracket to reach for at a scope boundary: it saves the context
    wholesale, so it cannot forget a field the way an explicit list of fields
    can.  What [f] produces is not context: the helpers it lifts go to the
    generation collecting them ({!collecting_lifted}).  Use the single-field
    {!with_field} brackets instead where the point is precisely that the rest of
    the scope's effects must escape. *)
let with_scope cx f =
  let saved = cx.ctx in
  Fun.protect ~finally:(fun () -> cx.ctx <- saved) f

(** Prepend bindings to the de Bruijn environment type stack.
    Also shifts all indices in {!cpp_binder_types} upward by [n] to account
    for the new bindings, keeping de Bruijn references consistent. *)
let push_env_binders cx (binders : env_binder list) =
  let n = List.length binders in
  let shift m =
    if n > 0 && not (IntMap.is_empty m) then
      IntMap.fold (fun k v acc -> IntMap.add (k + n) v acc) m IntMap.empty
    else m
  in
  set_lexical cx (fun l -> { l with cpp_binder_types = shift l.cpp_binder_types });
  set_lexical cx (fun l -> { l with env_types = Core.Lexenv.push binders l.env_types })

(** Prepend value bindings, innermost first. *)
let push_env_types cx (ids : (Id.t * Core.Type.t) list) =
  push_env_binders cx (List.map (fun (id, type_) -> { id; type_; role = Value }) ids)

(** Prepend a declaration's parameters, innermost first: each at a class type
    is a dictionary ({!parameter_role}). *)
let push_env_parameters cx (ids : (Id.t * Core.Type.t) list) =
  push_env_binders cx
    (List.map (fun (id, type_) -> { id; type_; role = parameter_role type_ }) ids)

(** Restore the de Bruijn environment type stack to a [saved] prefix, undoing
    whatever {!push_env_binders} did to {!cpp_binder_types} in between.

    A caller that saves and restores [env_types] by hand is closing a scope,
    and the binder types have to close with it: the entries for the binders
    being dropped go away, and everything the pushes shifted upward comes back
    down.  Leaving them shifted is worse than leaving them stale -- every
    surviving binder's recorded type then describes some other binder, so a
    concrete value can be read back as a box. *)
let restore_env_types cx (saved : Core.Lexenv.t) =
  let n = Core.Lexenv.depth cx.ctx.lexical.env_types - Core.Lexenv.depth saved in
  if n > 0 && not (IntMap.is_empty cx.ctx.lexical.cpp_binder_types) then
    set_lexical cx (fun l ->
        { l with
          cpp_binder_types =
            IntMap.fold (fun k v acc -> if k > n then IntMap.add (k - n) v acc else acc)
              l.cpp_binder_types IntMap.empty });
  set_lexical cx (fun l -> { l with env_types = saved })

(** Retrieve the Core type of the variable at de Bruijn index [i] (1-based). *)
let get_env_type cx (i : int) : Core.Type.t =
  (List.nth (cx.ctx.lexical.env_types :> env_binder list) (pred i)).type_

(** The binder at de Bruijn index [i] (1-based), or [None] when [i] is out of
    range (or non-positive). *)
let get_env_binder_opt cx (i : int) : env_binder option = Core.Lexenv.binder cx.ctx.lexical.env_types i

(** Like {!get_env_type} but returns [None] instead of raising when [i] is out
    of range (or non-positive). *)
let get_env_type_opt cx (i : int) : Core.Type.t option =
  Option.map (fun b -> b.type_) (get_env_binder_opt cx i)

(** The Core type of the innermost binder named [id], if any. *)
let env_type_of_id cx (id : Id.t) : Core.Type.t option =
  Option.map (fun b -> b.type_)
    (List.find_opt (fun b -> Id.equal b.id id) (cx.ctx.lexical.env_types :> env_binder list))

(** The lexical environment the traversal is generating code in. *)
let current_lexenv cx () : Core.Lexenv.t = cx.ctx.lexical.env_types

(** The Core binder of the variable at de Bruijn index [db] in [env], in the
    definition whose body is being generated ({!Core.Binder}): [env] binds
    the definition's Core binders, its parameters first, so the variable's
    level is the number bound outside it.  [site] is the let, bind or
    pattern binding it, where one does. *)
let core_binder cx ?site env db =
  Option.map
    (fun origin -> Core.Binder.make ~origin ~level:(List.length (fst env) - db) ?site ())
    cx.ctx.input.body_owner

(** The de Bruijn index of the innermost name [id] in a list of names,
    innermost first, the first numbered [db]; [None] if absent. *)

let rec index_of_name id db = function
  | [] -> None
  | x :: xs -> if Id.equal x id then Some db else index_of_name id (db + 1) xs

(** The Core binders of [params], parameters of a function whose body is
    generated under [env], by name: [env] gives no two binders in scope one
    name, so a parameter's is the binder [env] names so. *)
let parameter_binders cx env params =
  List.filter_map
    (fun (id, _) ->
      Option.bind (index_of_name id 1 (fst env)) (fun db ->
          Option.map (fun b -> (id, b)) (core_binder cx env db) ) )
    params

(** The Core binder of the local [id] in scope in [env], by name, as
    {!parameter_binders} has a parameter's, bound at [site] where one is
    given ({!core_binder}). *)
let local_binder cx ?site env id = Option.bind (index_of_name id 1 (fst env)) (core_binder cx ?site env)

(** The Core type of the variable at de Bruijn index [i] in [env], where it is
    a parameter of the declaration whose body is being generated
    ({!input.current_parameters}). *)
let parameter_type cx env i =
  match core_binder cx env i with
  | Some b when List.exists (Core.Binder.equal b) cx.ctx.input.current_parameters -> get_env_type_opt cx i
  | Some _ | None -> None

(** Reset the environment type stack to empty.
    Also clears {!cpp_binder_types} and the head's declared types
    ([declared_outer]). *)
let reset_env_types cx =
  set_lexical cx (fun l -> { l with env_types = Core.Lexenv.empty });
  set_lexical cx (fun l -> { l with cpp_binder_types = IntMap.empty; declared_outer = None })

(** Run [f] in a fresh escape-analysis scope, restoring the enclosing one
    afterwards.  Escape analysis runs at several nesting levels (lambdas,
    let-in expressions, top-level functions) and each level has its own set of
    safe bindings. *)
let with_escape_analysis cx ~(ret : Cpp_ir.Lowered.Type.t option) (f : Cpp_ir.Lowered.Type.t option -> 'a) : 'a =
  (* Prevent void optimization from leaking into IIFE/lambda bodies: when the
     outer function returns void, gen_stmts generates bare 'return;' for tt,
     but IIFE bodies return their own type (e.g. monostate), not void. *)
  let inner_return_type =
    match ret with
    | Some Cpp_ir.Type.Void -> None
    | rt -> rt
  in
  (* A lambda body is not part of the constructor expression that encloses it.
     Both flags make an unresolvable type variable erase to [std::any], which
     is right for a constructor's own arguments and wrong for the body of a
     lambda that merely happens to be one -- the lambda has its own binders
     and its own slots. *)
  with_scope cx @@ fun () ->
  cx.ctx <-
    { cx.ctx with
      lexical =
        { cx.ctx.lexical with
          (* The block may stand in a machine's turn. *)
          move_plan = Ownership_ir.Region.within ~enclosing:cx.ctx.lexical.move_plan Ownership_ir.Region.empty;
          in_constructor_expr = false };
      threaded = {match_param_counter = 0; cs_counter = 0} };
  f inner_return_type

