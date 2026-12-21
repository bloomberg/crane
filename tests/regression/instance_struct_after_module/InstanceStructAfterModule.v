(** Regression for a Crane bug found extracting qedb ([QCert/ForeignRuntime.v]'s
    [qedb_foreign_data]): the instance [i] of the file module
    [InstanceStructAfterModuleRuntime], lifted out of the module's struct to
    namespace scope, was emitted after that struct, with only [struct i;]
    before it, while the module's [static uint64_t f(const E<i::T> &x);]
    named [i::T]: [error: incomplete type 'i' named in nested name
    specifier].  A [Module] in one file nests [i] in its struct, in Rocq's
    order, and compiled.  Fixed by writing a lifted instance's struct ahead
    of its module's struct, as the nested one is; a method whose body calls
    the module's functions ([size := size_bool]) is declared in the
    instance's struct and defined after the module's.  Expected: [m = 1]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From CraneTestsRegression.instance_struct_after_module Require Import InstanceStructAfterModuleRuntime.

Module InstanceStructAfterModule.
Definition m : nat := InstanceStructAfterModuleRuntime.f (E true).
End InstanceStructAfterModule.

Crane Extraction "instance_struct_after_module" InstanceStructAfterModule.
