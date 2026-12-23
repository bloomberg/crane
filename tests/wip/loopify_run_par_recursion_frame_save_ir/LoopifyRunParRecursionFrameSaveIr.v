(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the frame save
    check.  [Loopify]; a recursive function computes one half in parallel with
    [async (sum k)] and calls itself for the other after [get_thread].  Without
    [Loopify], or with an accumulator in place of the call after it, it is
    extracted.  The C++ is right with the check off.
    Found by cranefuzz round 59 (hand probe).
    Expected: extracts; [t = 8]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Monad.ITree Mapping.Std.Par.
From Crane Require Extraction.
Local Open Scope itree_scope.

Set Crane Loopify.
Module LoopifyRunParRecursionFrameSaveIr.
Fixpoint sum (d n : nat) : nat :=
  match d with
  | O => n
  | S k =>
    run_par (f <- async (sum k) (n + 1) ;; x <- get_thread f ;;
             Ret (x + sum k n))
  end.

Definition t : nat := sum 2 1.
End LoopifyRunParRecursionFrameSaveIr.

Crane Extraction "loopify_run_par_recursion_frame_save_ir" LoopifyRunParRecursionFrameSaveIr.
