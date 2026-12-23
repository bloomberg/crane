(** The function given to [async] answers a function.  The future is one of a
    [crane::fn], and the lambda says it answers that, so [std::async] makes the
    future declared.
    Found by cranefuzz round 59 (hand probe).
    Expected: [t = 7]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Monad.ITree Mapping.Std.Par.
From Crane Require Extraction.
Local Open Scope itree_scope.

Module AsyncAnswersFunction.
Definition t : nat :=
  run_par (f <- async (fun a b : nat => a + b) 3 ;; g <- get_thread f ;; Ret (g 4)).
End AsyncAnswersFunction.

Crane Extraction "async_answers_function" AsyncAnswersFunction.
