(** Crane bug, found turning on [Set Crane Loopify] for qedb's engine (its
    LIKE matcher, [Contracts/Operators.v]'s [like_bytes]): a recursive
    function whose body applies a local fixpoint [any] that calls back into
    the outer function is loopified to a frame stack, but one frame's
    continuation still calls the local fixpoint as [_adopted_any(*t1)],
    which is never declared: [error: use of undeclared identifier
    '_adopted_any'].  Without [Set Crane Loopify] it compiles.  Expected:
    [m = true].  Present at fc591f524. *)
From Crane Require Import Mapping.NatInt.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope bool_scope.

Module LoopifyLocalFixInFrame.

Fixpoint matches (p t : list nat) : bool :=
  match p with
  | [] => match t with [] => true | _ => false end
  | _ :: rest =>
      (fix any (t : list nat) : bool :=
         matches rest t || match t with [] => false | _ :: t1 => any t1 end) t
  end.
Definition m : bool := matches [0] [1; 2].

End LoopifyLocalFixInFrame.

Set Crane Loopify.
Crane Extraction "loopify_local_fix_in_frame" LoopifyLocalFixInFrame.
