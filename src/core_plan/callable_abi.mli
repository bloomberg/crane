(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The C++ calling convention of a generated callable: its template head
    in final declaration order, each parameter with the origin it has and
    the way a call may supply it.

    The head is the third numbering a call moves between ({!Core.Scheme}).  A parameter that
    stands for a scheme variable keeps that variable's identity wherever the
    declaration put it -- after a phantom parameter was dropped, or a
    defaulted one moved last -- so a call maps an instantiation onto the head
    by identity and never by position.  A parameter C++ introduces -- a class
    dictionary, a deduced callable, one the declaration computes -- has an
    origin that is no scheme variable, and so cannot take a type argument
    meant for one.

    A callee has one plan, wherever it is generated: a function rendered
    inside a struct and the same function at namespace scope take one head.
    Every plan is decided before anything is rendered, by planning the
    unit's callables ({!Emit.Files.plan_callables}), and handed to the unit's
    stages in its context ({!Unit_plan.Context.t.callables}); generating a
    declaration only checks it ({!check}).
    Generating a declaration must reproduce its plan exactly, and a
    declaration generated with no plan is one the planning missed.  Both are
    reported under [CRANE_CHECK_IR]. *)

(** A C++ type, as a plan records it. *)
type ty = Cpp_ir.Lowered.Type.t

(** How a template parameter is declared, as a plan records it. *)
type kind = Cpp_ir.Lowered.phase Cpp_ir.Template.Parameter_kind.t

(** A parameter of one head. *)
module Template_param : sig
  type t

  (** The parameter's place in the head, from [0]. *)
  val position : t -> int

  (** The name the declaration gives the parameter. *)
  val name : t -> Names.Id.t

  (** Same position and same name. *)
  val equal : t -> t -> bool
end

(** What a template parameter stands for, which decides whether a call's
    type argument may be written at it. *)
type origin =
  | From_scheme of Core.Scheme.Var.t
      (** The callee's scheme variable this parameter declares. *)
  | From_instance of int
      (** The [k]th class dictionary the callable takes. *)
  | From_callable of int
      (** The type of the value parameter at this index, a callable the
          declaration deduces rather than spells. *)
  | Derived of Names.Id.t
      (** A parameter the declaration introduces for its own reasons, named
          so: none of a call's type arguments is its. *)

(** What the builder of a head knows of a parameter as it names it, and
    records rather than leaving the name to say: the callee's type variable
    [Core.Type.Variable i] it declares, the [k]th class dictionary it stands for, or the
    value parameter at index [i] whose callable type it deduces.  A
    parameter its builder records nothing for is [Derived]. *)
type minted =
  | Scheme_param of int
  | Instance_param of int
  | Callable_param of int

(** How a call may supply a template parameter. *)
type write_policy =
  | Writable  (** A call may write it, and must where nothing deduces it. *)
  | Deduce_only  (** No call writes it: C++ deduces it from an argument. *)
  | Defaulted of Cpp_ir.Lowered.Type.t
      (** A call may leave it to the default the declaration gives it. *)
  | Phantom of Cpp_ir.Lowered.Type.t
      (** A leading parameter no signature mentions, declared without a
          default: nothing deduces it, so a call writing anything after it
          writes it too, as this filler. *)

(** One parameter of a head. *)
type template_parameter = {
  id : Template_param.t;  (** its place and name *)
  origin : origin;  (** what it stands for *)
  kind : Cpp_ir.Lowered.phase Cpp_ir.Template.Parameter_kind.t;  (** how it is declared *)
  write : write_policy;  (** how a call may supply it *)
}

(** What the plan of a method adds: it is generated as a member of an
    inductive and called on its receiver, which carries the inductive's own
    variables. *)
type receiver = {
  dropped : Core.Scheme.Var.t list;
      (** The function's variables the method declares no parameter for: no
          signature or annotation of it mentions them. *)
  dropped_names : Names.Id.t list;
      (** The names those variables had in the method, its own variables
          included, which the function's scheme has no variable for. *)
  params : Cpp_ir.Lowered.Type.t list;
      (** The C++ types the method's parameters other than its receiver are
          declared at, in declaration order. *)
  ret : Cpp_ir.Lowered.Type.t;  (** The return type the method is declared at. *)
  return_only : Names.Id.t list;
      (** The method's own variables the return type alone mentions, which it
          spells erased there. *)
}

(** Why a callee's convention declares no template parameter for one of its
    scheme variables, so that no call writes a type argument for it. *)
type omission =
  | Class_carrier
      (** A higher-kinded class parameter: the instance's associated type,
          which the dictionary for it carries. *)
  | Unmentioned
      (** A variable the callee's type does not mention, where it mentions
          a higher-kinded one ([mbind]'s [B] only ever appears under the
          carrier [M B]). *)

(** The C++ types a function's value parameters are declared at, in
    declaration order, and the return type it is declared at: its signature
    after the relaxations of its head ({!relaxations}), ownership wrappers
    included. *)
type signature = {
  params : Cpp_ir.Lowered.Type.t list;  (** value parameters' types *)
  ret : Cpp_ir.Lowered.Type.t;  (** the return type *)
}

(** {2 Quantified parameters}

    A value parameter of quantified type ({!Core.Type.Forall}) takes a
    generic lambda ({!Generic_group}): it is a deduced callable, an [F &&]
    whatever else holds, constrained by nothing C++ could write of a
    polymorphic call, and it spells none of the variables its type names,
    which every call therefore writes. *)

(** [quantified_params ty]: the parameters of quantified type of a
    declaration of Core type [ty], each at its place among [ty]'s domains,
    with its quantifier. *)
val quantified_params : 'p Core.Type.at -> (int * 'p Core.Quantifier.t) list

(** The type variables {!quantified_params} name: explicit parameters of
    the head nothing deduces. *)
val quantified_tvars : 'p Core.Type.at -> Base.Core_util.IntSet.t

(** How a generic lambda, the value of a quantified type, takes its
    arguments: the tag [std::type_identity<T>] first where the quantifier
    ({!Core.Instantiation}) is [Tagged], then a parameter at each value
    arrow of the quantifier's body, in one group.  The type abstraction
    that makes such a lambda, the parameter that takes one and every
    instantiation that calls one read it here, so they cannot disagree. *)
module Generic_group : sig
  type 'a t = private {
    tag : 'a option;  (** the tag, where the quantifier is [Tagged] *)
    group : 'a list;  (** the parameters at the body's value arrows *)
  }

  (** [make instantiation ~tag group]: [group] after [tag ()] where
      [instantiation] is [Tagged]. *)
  val make : Core.Instantiation.t -> tag:(unit -> 'a) -> 'a list -> 'a t

  (** The tag, then the group: the parameters, or arguments, in order. *)
  val arguments : 'a t -> 'a list
end

(** The plan of one callable. *)
type t

(** The global the plan is of; for an instance's method, the instance
    ({!of_instance_method}). *)
val callee : t -> Names.GlobRef.t

(** How each of the callee's value parameters is passed
    ({!Cpp_ir.Param_mode}), in declaration order, where the plan is of a
    declaration generated here; a foreign plan does not say. *)
val modes : t -> Cpp_ir.Param_mode.t list option

(** The signature of the callee, where the plan is of a function generated
    here; a method's is in {!receiver}, a foreign plan does not say. *)
val signature : t -> signature option

(** Where the callee is a method, what its plan says of it as one. *)
val receiver : t -> receiver option

(** The head, in declaration order. *)
val template_head : t -> template_parameter list

(** The head as the declaration spells it: each parameter's kind and name,
    in order. *)
val declared_head : t -> Cpp_ir.Lowered.phase Cpp_ir.Template.parameters

(** What the relaxations that made the head out of the declaration's own
    decided ({!Head_relaxation}), in the order they were made: a
    declaration generated under the head is rewritten by each.  None for a
    foreign plan. *)
val relaxations : t -> Head_relaxation.t list

(** Whether the callee's convention keeps its scheme variable [v] -- does
    not omit it ({!omission}) -- as the plan was made. *)
val keeps : t -> Core.Scheme.Var.t -> bool

(** {!keeps} for the variable the callee's type spells [Core.Type.Variable (_, i)]: the
    crossing from the body's numbering.  One the plan does not know is
    kept. *)
val keeps_tvar : t -> int -> bool

(** The variables a call's dictionaries stand at, in order: those the
    convention omits, up to the last one its type mentions. *)
val dictionary_carriers : t -> Core.Scheme.Var.t list

(** The plan of a declaration of [callee] whose head is [temps], as
    {!Core_to_cpp.Functions} finalises it; [deduced_callables] are the declared
    positions of the value parameters the head deduces as an [F &&].
    [minted] is what the builders of [temps] recorded of each parameter, by
    the name they gave it; a parameter a relaxation added has no record,
    and is [Derived].  [scheme] is the callee's scheme, whose [i]th variable
    a parameter recorded as [Scheme_param i] declares; the first
    [phantom_prefix] of those are its leading phantoms.  A variable
    [relaxed] says the declaration relaxed out of its head declares nothing
    any more: the parameter left at it is [Derived].  [receiver] is what
    the plan of a method adds; [modes] how its value parameters are
    passed, in declaration order; [Core.Signature.t] what a function is declared
    at; [omitted] says why the convention omits a variable of [scheme], if
    it does. *)
val of_head :
  ?omitted:(Core.Scheme.Var.t -> omission option) ->
  ?phantom_prefix:int ->
  ?relaxed:(int -> bool) ->
  ?deduced_callables:Param_pos.orig Param_pos.pos list ->
  ?receiver:receiver ->
  ?modes:Cpp_ir.Param_mode.t list ->
  ?signature:signature ->
  ?relaxations:Head_relaxation.t list ->
  ?minted:(Names.Id.t * minted) list ->
  callee:Names.GlobRef.t ->
  scheme:Core.Scheme.Id.t option ->
  Cpp_ir.Lowered.phase Cpp_ir.Template.parameters ->
  t

(** The plan of the method [mf] of the struct of [instance]: its head, its
    parameters' types and its return type, [minted] what the struct's
    builder recorded of its parameters.  The method has no global of its
    own, so the plan's callee is the instance, and no scheme. *)
val of_instance_method :
  ?minted:(Names.Id.t * minted) list ->
  instance:Names.GlobRef.t ->
  Cpp_ir.Lowered.phase Cpp_ir.Field.Method.t ->
  t

(** Whether the value parameter at the declared position [pos] is a callable
    the head deduces as an [F &&]: the callee then calls it at its own
    instantiation.  None is, in a foreign plan. *)
val deduces_callable_at : t -> Param_pos.orig Param_pos.pos -> bool

(** The parameter declaring scheme variable [v], if the head has one. *)
val parameter_of_var : t -> Core.Scheme.Var.t -> template_parameter option

(** The same callee, with the same head; where a plan was recorded is not
    part of it. *)
val equal : t -> t -> bool

(** The plan's own invariants, as violations: positions and names unique
    and in order, every scheme origin the callee's scheme's, no origin
    declared twice. *)
val validate : t -> string list

(** {2 The decided plans} *)

(** A unit's plans: of its callables, the callables a function of it with
    none is assumed to deduce ({!deduces_callable}), its instance structs'
    methods, the foreign plans of the callees it names that it does not
    generate ({!with_foreign}), and of the class fields it calls through an
    instance ({!with_projections}). *)
type decided

(** No plans. *)
val undecided : decided

(** [decide ~callables ~assumed ~instance_methods ()] are the plans
    [callables], [assumed], and [instance_methods] -- for each instance,
    each method's by name -- as one value, with no foreign or projection
    plan, and with [earlier_modes], how the callables the earlier units of
    a separate extraction generated pass their parameters ({!call_modes}).
    When checking, a plan {!validate} rejects, or a callee planned twice
    with two heads, is a violation. *)
val decide :
  ?earlier_modes:Cpp_ir.Param_mode.t list Names.GlobRef.Map_env.t ->
  callables:t list ->
  assumed:(Names.GlobRef.t * Param_pos.orig Param_pos.pos list) list ->
  instance_methods:(Names.GlobRef.t * (Names.Id.t * t) list) list ->
  unit ->
  decided

(** Require that local ABI planning ran, including for a unit without callables. *)
val require_local_plans : decided -> unit

(** Checks the head a declaration is generated with against its plan in
    [d], adding nothing: under [CRANE_CHECK_IR] a different head, or a
    declaration generated with no plan, is an error. *)
val check : decided -> t -> unit

(** The plan of a declaration. *)
val lookup : decided -> Names.GlobRef.t -> t option

(** How a call of [r] passes each argument: as [r]'s plan in [d] says, or,
    for a callable an earlier unit of a separate extraction generated --
    which this unit plans as foreign, and whose foreign plan does not say --
    as that unit decided.  [None] where neither says. *)
val call_modes : decided -> Names.GlobRef.t -> Cpp_ir.Param_mode.t list option

(** The parameter modes of every callable [d] plans, and of every one an
    earlier unit planned: what a later unit's {!decide} is given as
    [earlier_modes]. *)
val decided_modes : decided -> Cpp_ir.Param_mode.t list Names.GlobRef.Map_env.t

(** {!lookup} for a declaration that is generated: an anomaly where planning
    made it no plan. *)
val planned : decided -> Names.GlobRef.t -> t

(** The plan of the method [name] of [instance]'s struct. *)
val instance_method : decided -> instance:Names.GlobRef.t -> Names.Id.t -> t option

(** {!instance_method} for a method that is generated: an anomaly where
    planning made it no plan. *)
val planned_instance_method : decided -> instance:Names.GlobRef.t -> Names.Id.t -> t

(** {!check} for the method [name] of [instance]'s struct. *)
val check_instance_method : decided -> instance:Names.GlobRef.t -> Names.Id.t -> t -> unit

(** Whether a call to [r] passes the callable it declares at [pos] to a
    deduced [F &&]: as [r]'s plan says ({!deduces_callable_at}), or where it
    has none as its call sites assume ({!decide}). *)
val deduces_callable : decided -> Names.GlobRef.t -> Param_pos.orig Param_pos.pos -> bool

(** The plan of a callable Crane does not generate here -- a custom mapping,
    a declaration of another file or library -- as the conventions its call
    sites assume state it: [instances] dictionaries first, then one parameter per variable [kept] keeps, in
    order and no more than [reachable] of them, of those the ones its
    declaration [declared] -- a variable its type spells nowhere is no
    parameter -- a template-template one
    where [higher_kinded] says so, a [relaxed] one a [Derived] parameter
    defaulted to [void], the first [phantom_prefix] of them phantoms, each
    variable omitted as [omitted] says. *)
val foreign :
  ?omitted:(Core.Scheme.Var.t -> omission option) ->
  ?instances:int ->
  ?higher_kinded:(Core.Scheme.Var.t -> bool) ->
  ?kept:(Core.Scheme.Var.t -> bool) ->
  ?reachable:int ->
  ?declared:(Core.Scheme.Var.t -> bool) ->
  ?relaxed:(int -> bool) ->
  ?phantom_prefix:int ->
  callee:Names.GlobRef.t ->
  scheme:Core.Scheme.Id.t option ->
  unit ->
  t

(** [with_foreign d derive callees] is [d] with the {!foreign} plan
    [derive r] gives each of [callees] with no plan of its own, or only a
    method's, as the unit's plan of [r]: planned with no dictionary, before
    anything is rendered, by a [derive] that reads [d]'s plans without
    foreign ones.  Replaces [d]'s foreign plans. *)
val with_foreign : decided -> (Names.GlobRef.t -> t) -> Names.GlobRef.t list -> decided

(** The plan in [d] of [callee], or else its foreign one, with
    [instances] dictionaries: the one {!with_foreign} planned, or where it
    planned none, {!foreign}'s.  Under [CRANE_CHECK_IR] a planned one is
    checked against {!foreign}'s, and emission finding none planned is a
    violation: every callee a body names is planned before bodies are
    generated.  A method's call is still planned against its foreign one: it is
    written as its function's call would be, then printed on the receiver
    without the variables the receiver carries or
    {!dropped_positions}. *)
val plan :
  decided ->
  ?omitted:(Core.Scheme.Var.t -> omission option) ->
  ?instances:int ->
  ?higher_kinded:(Core.Scheme.Var.t -> bool) ->
  ?kept:(Core.Scheme.Var.t -> bool) ->
  ?reachable:int ->
  ?declared:(Core.Scheme.Var.t -> bool) ->
  ?relaxed:(int -> bool) ->
  ?phantom_prefix:int ->
  Names.GlobRef.t ->
  scheme:Core.Scheme.Id.t option ->
  t

(** [with_projections d derive fields] is [d] with [derive x] as the unit's
    plan of a call of each class field [x] of [fields] through a concrete
    instance, planned before anything is rendered.  Replaces [d]'s
    projection plans. *)
val with_projections : decided -> (Names.GlobRef.t -> t) -> Names.GlobRef.t list -> decided

(** The plan {!with_projections} made in [d] of a call of the class field
    [x] through a concrete instance.  Under [CRANE_CHECK_IR] it is checked
    against [derive x]; emission finding none planned is a violation. *)
val projection : decided -> (Names.GlobRef.t -> t) -> Names.GlobRef.t -> t

(** How many foreign plans [d] holds, and how many emission found planned
    or derived itself. *)
val report_foreign : decided -> string

(** The places, among the variables of the function [r] was made from, of
    those the method [r] dropped ({!receiver}); none where [r] is not a
    planned method. *)
val dropped_positions : decided -> Names.GlobRef.t -> int list

(** The C++ types the planned method [r]'s parameters other than its
    receiver are declared at ({!receiver}); [None] where [r] is not a
    planned method. *)
val method_params : decided -> Names.GlobRef.t -> Cpp_ir.Lowered.Type.t list option

(** The callee's Core type the plan was made against: the plain type
    beside the declared signature ({!Core.Signature.t}), before the head's relaxations,
    in the callee's own variables, which a call's C++ head is rebuilt from
    at the call's instantiation.  [None] for a global with no recorded
    type. *)
val core_type : t -> Core.Type.t option

(** [applied_tvars d r]: the variables of [r]'s Core type applied to
    arguments, by number, to how many: its plan's, or its recorded type's
    where nothing plans it. *)
val applied_tvars : decided -> Names.GlobRef.t -> int Int.Map.t

(** [planned_core_type d r] -- {!core_type} of [d]'s plan of [r], decided,
    foreign or a projection's, without planning one; [None] where none is
    planned. *)
val planned_core_type : decided -> Names.GlobRef.t -> Core.Type.t option option
