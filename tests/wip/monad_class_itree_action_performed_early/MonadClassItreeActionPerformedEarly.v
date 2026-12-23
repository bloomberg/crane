(** Crane bug: wrong effects.  A class of monads has an instance at
    [itree ioE], and a function over any monad is called at it.  The action is
    performed where it is passed, and the function gets its answer:
      return prog<mio>([]() { std::cout << "t"; return UINT64_C(2); }());
    So [t] prints "t" and not "tt", and [t_when] prints "no", though the
    action is not used.  Under [CRANE_CHECK_IR=1] extraction stops in the
    typed fit check instead.  An action passed as a function, [nat -> M nat],
    is performed when it should be.
    Found by cranefuzz round 59 (hand probe).
    Expected: [t] prints "tt" and answers 4, [t_when] prints
    nothing and answers 3. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module MonadClassItreeActionPerformedEarly.
Class Mon (M : Type -> Type) :=
  { mret : forall A, A -> M A;
    mbind : forall A B, M A -> (A -> M B) -> M B }.

#[local] Instance mio : Mon (itree ioE) :=
  { mret := fun A x => Ret x; mbind := fun A B m k => ITree.bind m k }.

Definition prog {M} `{Mon M} (tick : M nat) : M nat :=
  mbind _ _ tick (fun x => mbind _ _ tick (fun y => mret _ (x + y))).

Definition t : itree ioE nat := prog (print "t" ;; Ret 2).

Definition whenm {M} `{Mon M} (b : bool) (m : M unit) : M unit :=
  if b then m else mret _ tt.

Definition t_when : itree ioE nat := whenm false (print "no") ;; Ret 3.
End MonadClassItreeActionPerformedEarly.

Crane Extraction "monad_class_itree_action_performed_early" MonadClassItreeActionPerformedEarly.
