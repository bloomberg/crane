(** Under separate extraction a type's struct has its name capitalized.  In a
    module inside another, an inductive type of the module's own name would
    then be a member of the name of its class, which C++ refuses: it keeps
    the name as declared, [Outer::Stack::stack].
    Expected: [t = 2]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.

Module Outer.
Module Stack.
  Inductive stack : Type := Empty : stack | Push : nat -> stack -> stack.

  Fixpoint size (s : stack) : nat :=
    match s with Empty => 0 | Push _ r => S (size r) end.
End Stack.
End Outer.

Definition t : nat :=
  Outer.Stack.size (Outer.Stack.Push 3 (Outer.Stack.Push 4 Outer.Stack.Empty)).

Crane Separate Extraction t.
