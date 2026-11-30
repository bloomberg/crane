(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Mapped identities held in a local (Descriptor.v, [LocalStorage]).

    A variable bound to a fresh identity of a mapped type declaring
    [LocalStorage] -- a call of an operation the instance gives a
    [LocalConstruction] ({!Structured_operation.lower_local}) -- every later
    use of which is the operand of one of its view conversions outside any
    lambda, is a local of the instance's [local_cpp] type, initialised by
    the construction ([A x = v;], [std::vector<A> x(n, d);]) in place of the
    canonical owner, each view of it spelled by [local_view].  A use inside
    a lambda that runs where it is written, borrowing its scope, counts:
    the lambda does not outlive the scope.  The local is never passed as
    the canonical value, returned, stored or captured by a lambda that may
    outlive its scope, so nothing outlives the scope that declares it.
    A local nothing reads is dropped, with every store into it; the
    arguments of its creation that do something are still evaluated.

    Under [CRANE_CHECK_IR] each local is checked to be only lent to calls
    ({!Base.Probe.violation} ["local storage"]).

    A pass of {!Pipeline}, after {!View_args}. *)

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
