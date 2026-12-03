(** Crane bug, found extracting qedb ([QCert/ForeignRuntime.v]'s
    [qedb_foreign_data]), after the fixes for [class_field_type_qualified]
    and [class_field_value_at_instance_type]: the instance [i] of the file
    module [InstanceStructAfterModuleRuntime] is emitted as a struct after
    the module's struct, with only [struct i;] before it, but the module's
    [static uint64_t f(const E<i::T> &x);] names [i::T]: [error: incomplete
    type 'i' named in nested name specifier].  Needs the instance in a file
    module of its own (a [Module] in one file keeps [i] nested and
    compiles) and a field whose value is one of that module's functions
    (with [n : nat] instead of [size], [f] becomes a method and it
    compiles).  In qedb the same struct also comes out with a ToString
    field aliased to an unrelated type and an [EqDec<T3>] naming an
    undeclared [T3].  Expected: [m = 1].  Present at 26230590f. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
From CraneTestsWIP.instance_struct_after_module Require Import InstanceStructAfterModuleRuntime.

Module InstanceStructAfterModule.
Definition m : nat := InstanceStructAfterModuleRuntime.f (E true).
End InstanceStructAfterModule.

Crane Extraction "instance_struct_after_module" InstanceStructAfterModule.
