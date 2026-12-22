(** Crane bug: wrong effects.  An action named by a [let] is performed where it
    is named, once, and not where it is used: [twice] prints "x" and not "xx",
    [never] prints "x" although its action is not used, and [after] prints
    "xy".  In [never] the action is a parameter, which arrives suspended and
    which the [let] performs:
      uint64_t k = m(std::monostate{});
    An action passed to a top-level function is performed where the function
    uses it, so [when_ false act] is right.
    Found by cranefuzz round 57 (FZ_EFF, against Model.Spec.exec).
    Expected: [twice] prints "xx", [never] nothing, [after] "yx". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module LetBoundActionPerformedOnce.
Definition twice : itree ioE nat :=
  let act : itree ioE unit := print "x" in
  act ;; act ;; Ret 1.

Definition choose (m : itree ioE nat) (b : bool) : itree ioE nat :=
  let k := m in if b then k else Ret 0.
Definition never : itree ioE nat := choose (print "x" ;; Ret 1) false.

Definition after : itree ioE nat :=
  let act : itree ioE unit := print "x" in
  print "y" ;; act ;; Ret 2.
End LetBoundActionPerformedOnce.

Crane Extraction "let_bound_action_performed_once" LetBoundActionPerformedOnce.
