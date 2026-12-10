(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The plan facts an extraction accumulates over its units.  See
    [accumulated_plan.mli]. *)

open Names

type t = {
  modules : Core_plan.Module_plan.layout;
  pointer_fields : Core_plan.Pointer_fields.t;
  unmerged_wrappers : ModPath.t CString.Map.t;
  promoted_inductives : Core.Ref.User.Set.t;
  accessors : Unit_plan.Cpp_state.accessors;
  nested_structs : Unit_plan.Cpp_state.nested_struct_owner list CString.Map.t;
  instance_promoted_types : (Id.t * Core.Type.t) list Core.Ref.Can.Map.t;
  callable_modes : Cpp_ir.Param_mode.t list GlobRef.Map_env.t;
}

let start ~accessors =
  { modules = Core_plan.Module_plan.no_layout;
    pointer_fields = Core_plan.Pointer_fields.none;
    unmerged_wrappers = CString.Map.empty;
    promoted_inductives = Core.Ref.User.Set.empty;
    accessors;
    nested_structs = CString.Map.empty;
    instance_promoted_types = Core.Ref.Can.Map.empty;
    callable_modes = GlobRef.Map_env.empty }

let context t (u : Unit_plan.Context.t) =
  { u with
    modules = t.modules;
    pointer_fields = t.pointer_fields;
    unmerged_wrappers = t.unmerged_wrappers;
    accessors = t.accessors;
    nested_structs = t.nested_structs;
    promoted_inductives = t.promoted_inductives;
    instance_promoted_types = t.instance_promoted_types }


let for_next_unit t = {t with modules = Core_plan.Module_plan.for_next_unit t.modules}
