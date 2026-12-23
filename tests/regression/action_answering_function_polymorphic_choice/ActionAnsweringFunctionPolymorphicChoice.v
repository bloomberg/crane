(** A polymorphic function given actions that answer a function: [pick] at
    [A := itree ioE (nat -> nat)].  The call writes [A], and the event type
    [ioE], opaque but not written by the mapping, is in no type C++ deduces
    from, so neither argument is boxed: each thunk reaches [pick] as the
    [crane::fn] [A] is.  [t] prints "a" and answers 4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ActionAnsweringFunctionPolymorphicChoice.
Definition pick {A : Type} (c : bool) (x y : A) : A := if c then x else y.

Definition t : itree ioE nat :=
  f <- pick true (print "a" ;; Ret (fun x : nat => x + 1)) (Ret (fun _ => 1)) ;;
  Ret (f 3).
End ActionAnsweringFunctionPolymorphicChoice.

Crane Extraction "action_answering_function_polymorphic_choice" ActionAnsweringFunctionPolymorphicChoice.
