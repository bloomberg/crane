(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [f] fails with
      control IR: the calls the loop of ...f jumps at are not its Continues
    [f], a member function of [d] that calls itself in tail position, returns
    a [d (d A)]; returning [nat] or [d A], the check accepts.  The type [e]
    must come first, as in [method_param_at_own_type].  The C++ is right
    without the check.
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: extracts; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module MethodLoopNestedTypeControlIr.
Inductive e (A : Type) : Type := E : e A | F : e A -> A -> e A -> e A.

Inductive d (A : Type) : Type := K0 : d A | K1 : d A -> d A.
Arguments K0 {A}.
Arguments K1 {A}.

Fixpoint f {A : Type} (t : d A) (a : d nat) {struct t} : d (d A) :=
  match t with K1 q => f q (K1 a) | _ => K0 end.

Definition t : nat :=
  match f (K1 (K0 (A := nat))) K0 with K0 => 1 | _ => 2 end.
End MethodLoopNestedTypeControlIr.

Crane Extraction "method_loop_nested_type_control_ir" MethodLoopNestedTypeControlIr.
