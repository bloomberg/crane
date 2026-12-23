(** Under [Loopify] a recursive function computes one half in parallel with
    [async (sum k)] and calls itself for the other after [get_thread]: the frame
    saves the future.
    Found by cranefuzz round 59 (hand probe).
    Expected: [t = 8]. *)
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
