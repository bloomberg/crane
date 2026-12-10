(** Crane bug: under [Mapping.DequeList], [fold_right] whose accumulator is
    a [sig] over a function, [{x : nat -> nat | True}] (a [sig] is its
    witness in C++), does not compile: "no viable overloaded '='".  The
    mapping's template deduces its accumulator [_a] from the initial value,
    a bare lambda, and assigns it the step's result, another lambda.  A
    variant of round 20's [deque_fold_function_acc], whose fix converts a
    function-typed accumulator to [crane::fn] but not one inside a [sig].
    Found by cranefuzz (round 44, default mode, seed 44001).
    Expected: compiles, [f [5] 1 = 6], [f [] 1 = 0]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt Mapping.DequeList.
From Stdlib Require Import List. Import ListNotations.

Module DequeFoldSigFunctionAcc.
Definition f (l : list nat) : {x : nat -> nat | True} :=
  fold_right (fun (y : nat) (_ : {x : nat -> nat | True}) =>
                exist (fun _ : nat -> nat => True) (fun n : nat => n + y) I)
             (exist (fun _ : nat -> nat => True) (fun _ : nat => 0) I) l.
End DequeFoldSigFunctionAcc.

Crane Extraction "deque_fold_sig_function_acc" DequeFoldSigFunctionAcc.
