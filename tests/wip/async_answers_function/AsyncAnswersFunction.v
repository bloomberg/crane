(** Crane bug: compile error, "no viable conversion from
    'shared_future<(lambda ..)>' to 'shared_future<crane::fn<uint64_t
    (uint64_t)>>'".  The function given to [async] answers a function.  The
    future is declared of a [crane::fn], and [std::async] makes one of the
    lambda.  An answer that is a number, a pair, a list or an option
    compiles.
    Found by cranefuzz round 59 (hand probe).
    Expected: compiles; [t = 7]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Monad.ITree Mapping.Std.Par.
From Crane Require Extraction.
Local Open Scope itree_scope.

Module AsyncAnswersFunction.
Definition t : nat :=
  run_par (f <- async (fun a b : nat => a + b) 3 ;; g <- get_thread f ;; Ret (g 4)).
End AsyncAnswersFunction.

Crane Extraction "async_answers_function" AsyncAnswersFunction.
