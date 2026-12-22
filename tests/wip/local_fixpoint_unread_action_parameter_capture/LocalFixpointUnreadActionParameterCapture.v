(** Crane bug: compile error, "use of undeclared identifier 'a'".  A local
    fixpoint has a parameter that is an action and is never read, and uses the
    enclosing function's parameter [a].  It is lifted to a function of the
    module, and [a] is not passed to it:
      template <typename T1>
      static uint64_t p_crane_go(const uint64_t n,
                                 const crane::fn<uint64_t(std::monostate)>) {
        if (n == 0) { return a; } ..
      }
    With the action performed in the body, or with a [nat] or a function in
    its place, it compiles.
    Found by cranefuzz round 58 (FZ_EFFX, FZ_SEP).
    Expected: compiles; [t] prints nothing and answers 4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module LocalFixpointUnreadActionParameterCapture.
Definition p (a : nat) : itree ioE nat :=
  (fix go (n : nat) (x : itree ioE nat) {struct n} : itree ioE nat :=
     match n with
     | O => Ret a
     | S k => go k (Ret k)
     end) 1 (Ret 0).

Definition t : itree ioE nat := p 4.
End LocalFixpointUnreadActionParameterCapture.

Crane Extraction "local_fixpoint_unread_action_parameter_capture" LocalFixpointUnreadActionParameterCapture.
