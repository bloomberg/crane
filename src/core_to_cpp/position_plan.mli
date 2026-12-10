(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The C++ type each coercion's position is generated against, planned
    from Core ahead of lowering.

    It runs once per region (a body, or a lambda's body), from
    {!Lowering_state.with_region} through the
    {!Lowering_state.plan_positions} hook, after {!Representation_plan}
    has planned the region's reads; lowering then reads the answers from
    {!Lowering_state.lexical.planned_positions}.


    A coercion ([Core.Expr.Coerce], [Core.Expr.Boxed_value],
    [Core.Expr.Lambda_group_barrier]) is lowered against the type of the
    position it fills: the parameter a global call passes it at, the return type
    of the region whose result it is, a constructor's field.  The plan walks a
    region's Core body and gives each coercion's occurrence that type, by the
    decisions lowering makes for each position ({!Calls.plan_call},
    {!Calls.argument_position},
    {!Constructors.regular_field},
    {!Constructors.record_field},
    {!Constructors.custom_field}), carrying the slot each value
    is built into as lowering threads it.  A lambda's body is planned as a
    region of its own, where its return type is known.  A position that
    states no type is planned at none. *)

(** [region ~ret ~outer ~reads body] -- the planned position type of each
    coercion in [body], a region generated in the binders [outer] returning
    at [ret], its variable reads planned as [reads]. It also returns the
    regular operand destinations of eligible direct calls for reuse by lowering. *)
val region :
  Lowering_state.t -> ret:Cpp_ir.Lowered.Type.t option -> outer:Core.Lexenv.t ->
  reads:(Core.Occurrence.t * Lowering_state.Planned_read.t) list ->
  Core.Expr.t ->
  (Core.Occurrence.t * Cpp_ir.Lowered.Type.t option) list * Lowering_state.call_arguments list
