(** Crane bug: compile error under separate extraction, "member 'Stack' has
    the same name as its class".  Inside another module, a module holds an
    inductive type of its own name in lower case; the type's struct is
    capitalized and lands in the module's struct:
      struct Stack { struct Stack { .. }; .. };
    At the top of the file the two become one struct, and it compiles.  So do
    [Crane Extraction], and a record or an enumeration in place of the
    inductive type.
    Found by cranefuzz round 56 (FZ_MORE, FZ_SEP: a functor).
    Expected: compiles; [t = 2]. *)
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
