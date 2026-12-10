(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The plan facts an extraction accumulates over its units: what a unit is
    planned and rendered with of its own plan and of the plans of the units
    extracted before it.  A separate extraction renders one unit per file,
    and a later unit reads what an earlier one decided -- how an earlier
    file's inductive is promoted, which of its constants are accessors,
    which wrapper struct holds it -- so the driver threads this value from
    unit to unit ([Extract_env.print_per_library]): a unit starts from what
    the earlier ones leave ({!for_next_unit}), and its planning extends it
    one decision at a time, each extension held by the unit's context
    ({!context}) for the rest of the unit. *)

open Names

type t = {
  modules : Core_plan.Module_plan.layout;
      (** The layout: where each declaration lives and what it is called
          ({!Core_plan.Module_plan.extend}). *)
  pointer_fields : Core_plan.Pointer_fields.t;
      (** The fields each constructor struct stores behind the pointer. *)
  unmerged_wrappers : ModPath.t CString.Map.t;
      (** The wrapper structs that hold declarations, by name, each with
          the module it wraps. *)
  promoted_inductives : Core.Ref.User.Set.t;
      (** The inductives promoted to their eponymous module's struct. *)
  accessors : Unit_plan.Cpp_state.accessors;
      (** The constants emitted as accessor functions. *)
  nested_structs : Unit_plan.Cpp_state.nested_struct_owner list CString.Map.t;
      (** The structs written inside another struct, by name. *)
  instance_promoted_types : (Id.t * Core.Type.t) list Core.Ref.Can.Map.t;
      (** The concrete types each instance gives its class's promoted
          variables. *)
  callable_modes : Cpp_ir.Param_mode.t list GlobRef.Map_env.t;
      (** How each callable an earlier unit generated passes its
          parameters, by callee: a later unit plans it as foreign, and a
          foreign plan does not say ({!Core_plan.Callable_abi.call_modes}). *)
}

(** What the first unit of an extraction starts from: [accessors], those
    a pre-scan of the whole program found, and nothing else. *)
val start : accessors:Unit_plan.Cpp_state.accessors -> t

(** [context t u] is the unit's context [u] holding the facts of [t] its
    readers read off it: every one. *)
val context : t -> Unit_plan.Context.t -> Unit_plan.Context.t

(** What the next unit of the extraction starts from, once a unit planned
    [t]: [t] without the facts that belong to one unit, the per-unit
    layout ({!Core_plan.Module_plan.for_next_unit}).  The callable plans are the
    unit's own ({!Unit_plan.Context.t.callables}): a callee another unit defines
    is planned as foreign ({!Core_plan.Callable_abi.with_foreign}), with
    the parameter modes its unit decided ({!t.callable_modes}). *)
val for_next_unit : t -> t
