(** Crane bug: compile error, "no viable conversion from 'const rose' to
    'const rose *'".  Under [Loopify] and [BoxedFields], a function over a
    rose tree whose recursive call is on the elements of the [list rose]
    field pushes the element itself where the frame holds a pointer:
      _stack.emplace_back(_call{crane::unbox(b)});
    with no [&].  [fold_left] ([sum]), [map] ([mirror]) and a nested fixpoint
    ([size]) all fail; either flag alone is right.
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: compiles; [t_sum = 6], [t_mirror = 13], [t_size = 3]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Set Crane BoxedFields.
Module LoopifyBoxedRoseFold.
Inductive rose : Type := R : nat -> list rose -> rose.

Fixpoint sum (r : rose) : nat :=
  match r with R n ks => fold_left (fun a k => a + sum k) ks n end.

Fixpoint mirror (r : rose) : rose :=
  match r with R n ks => R n (rev (map mirror ks)) end.

Fixpoint size (r : rose) : nat :=
  match r with
  | R _ ks => S ((fix go (l : list rose) : nat :=
                    match l with [] => 0 | x :: q => size x + go q end) ks)
  end.

Definition v : rose := R 1 [R 2 []; R 3 []].
Definition t_sum : nat := sum v.
Definition t_mirror : nat :=
  match mirror v with R n (R m _ :: _) => n * 10 + m | _ => 0 end.
Definition t_size : nat := size v.
End LoopifyBoxedRoseFold.

Crane Extraction "loopify_boxed_rose_fold" LoopifyBoxedRoseFold.
