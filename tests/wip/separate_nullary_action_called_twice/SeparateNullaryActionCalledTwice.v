(** Crane bug: compile error, "called object type 'void' is not a function or
    function pointer".  Under separate extraction, an action without parameters
    is a function, and a use of it is called twice over:
      p()();
    With a parameter ([p (n : nat)]) or under [Crane Extraction] it
    compiles.
    Found by cranefuzz round 57 (FZ_EFF, FZ_SEP).
    Expected: compiles; [t] prints "x". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module SeparateNullaryActionCalledTwice.
Definition p : itree ioE unit := print "x".

Definition t : itree ioE nat := p ;; Ret 1.
End SeparateNullaryActionCalledTwice.

Crane Separate Extraction SeparateNullaryActionCalledTwice.
