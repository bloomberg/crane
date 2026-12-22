(** A local function answering [itree E unit], lifted out of [t] as a member
    of its own: a plain function, no specialization of a template, whose
    [void] body returns no value.
    Expected: [t] prints "xxy". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module LocalEffectFunctionSpecialization.
Fixpoint ys (n : nat) : string :=
  match n with O => "x" | S k => cat (ys k) "y" end.

Definition t : itree ioE nat :=
  let act := fun n : nat => print (ys n) : itree ioE unit in
  act 0 ;; act 1 ;; Ret 1.
End LocalEffectFunctionSpecialization.

Crane Extraction "local_effect_function_specialization" LocalEffectFunctionSpecialization.
