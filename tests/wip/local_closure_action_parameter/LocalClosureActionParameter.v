(** Crane bug: wrong effects.  A local function takes an action and performs it
    twice.  Its parameter is a [std::monostate], and the caller performs the
    action while passing it:
      crane::fn<void(std::monostate)> w = [](const std::monostate &m) { .. };
      w([]() { std::cout << "x"; return std::monostate{}; }());
    A top-level function takes the action suspended.  Under
    [CRANE_CHECK_IR=1] extraction stops in the typed fit check.
    Found by cranefuzz round 57 (hand probe after FZ_EFF).
    Expected: [t] prints "xx". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module LocalClosureActionParameter.
Definition t : itree ioE nat :=
  let w := fun m : itree ioE unit => m ;; m in
  w (print "x") ;; Ret 1.
End LocalClosureActionParameter.

Crane Extraction "local_closure_action_parameter" LocalClosureActionParameter.
