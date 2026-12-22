(** Crane bug: compile error, "no function template matches function template
    specialization 't_crane_act'" and "explicit specialization cannot have a
    storage class".  A local function answering [itree E unit] is lifted out of
    [t] as a member with an empty template parameter list, and its [void] body
    returns a value:
      template <> static void t_crane_act(const uint64_t n) {
        ..
        return std::monostate{};
      }
    Found by cranefuzz round 57 (hand probe after FZ_EFF).
    Expected: compiles; [t] prints "xxy". *)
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
