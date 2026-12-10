(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What analysing a unit's structure observed about the program: facts, and
    no backend decisions -- those are {!Target_plan}'s.

    Computed by {!analyze} as a value, from the structure alone, before
    anything is rendered. *)

type t = {
  used_customs : Core.Ref.User.Set.t;
      (** The custom-extracted references the structure names -- a
          constructor's inductive with it -- whose imports its header
          includes, with those of any further custom emitting them names. *)
  higher_order_projections : Core.Ref.User.Set.t;
      (** The projections used as function values rather than as field
          accessors, which need a standalone definition. *)
  effects : Core_plan.Effects.t;
      (** Which applications are a monad's [bind] or [ret], and the mode
          each is generated in. *)
}

(** [analyze struc] observes one unit's structure; it writes nothing. *)
val analyze : Core.Program.t -> t

(** What analysing the whole normalized program observed, before it is split into
    units: interprocedural summaries, fixed points over every function. *)
type program = {
  throwing_values : Names.GlobRef.t list;
      (** The definitions whose body only throws. *)
  parameter_ownership : (Names.GlobRef.t * bool list) list;
      (** Which parameters of each function it owns rather than borrows,
          innermost first ({!Core_plan.Ownership.summarize}). *)
  parameter_access : Core_plan.Access.t;
      (** What each function does with its parameters, and which functions
          are named as values ({!Core_plan.Access.summarize}). *)
  recursive_groups : Core_plan.Recursive_groups.t;
      (** Which functions recurse through which. *)
  partner_closure_params : (Names.GlobRef.t * int list) list;
      (** Which parameters of each function a call from its recursive group
          passes a closure for ({!Core_to_cpp.Callable_params.partner_closure_params}). *)
  reusing_matches : Core.Ref.User.Set.t;
      (** The functions whose matches may reuse the cell they take apart
          ({!Core_plan.Ownership.reusing_matches}). *)
  recursion : Core_plan.Recursion.t;
      (** How each function recurses through itself. *)
  control : Core_to_control.Lower_control.t;
      (** The control the recursion plan lowers to ({!Control_ir}). *)
  opens : Base.Core_util.Supply.t;
      (** The supply the program's open annotations are drawn from
          ({!Core_passes.Phase.open_supply}), which lowering goes on
          drawing from. *)
}

(** [analyze_program p] analyses the normalized program [p].  Its one write
    is the enum inductives {!Core_plan.Method_registry.create} registers
    ({!Base.Table.add_enum_inductive}), a property of their declarations. *)
val analyze_program : Core_to_cpp.Lowering_state.t -> Core_plan.Normal_form.t -> program

(** What lowering reads of [program] ({!Core_to_cpp.Lowering_state.program_facts}). *)
val lowering : program -> Core_to_cpp.Lowering_state.program_facts

(** Whether two analyses of a unit observed the same facts: under
    [CRANE_CHECK_IR] a unit is analysed twice and the two must agree. *)
val equal : t -> t -> bool
