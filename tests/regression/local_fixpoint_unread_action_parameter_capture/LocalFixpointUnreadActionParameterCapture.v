(** A local fixpoint applied where it is written, with a parameter that is an
    action it never reads, is lifted to a function of the module; the
    enclosing function's parameter [a], which its body reads, becomes a
    trailing parameter of the helper, and the call passes it.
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
