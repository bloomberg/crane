(** Crane bug, WRONG RESULT (heap-use-after-free): the case that the fix
    of [deque_loop_head_use_after_free] misses.  Under [Set Crane Loopify]
    and [Mapping.DequeList], the accumulator is a closure that captures the
    list's head.  The head is bound by reference, and the closure copies it
    only after the list, and the head with it, is overwritten:
      const uint64_t &t = cur_l.front();
      std::deque<uint64_t> r = std::deque<uint64_t>(cur_l.begin() + 1, cur_l.end());
      cur_l = std::move(r);
      cur_f = [=](uint64_t x) { return cur_f(x) * 3 + t; };
    The read inside the lambda is not seen as a read of the head.  Nor is one
    in the statements an accumulator that is an [if], a [match] or a [let] is
    written as ([t_if], [t_let]): those run after the list is overwritten.
    A list of closures, and a head that is a list or a pair, fail alike.  With the
    list before the accumulator, without Loopify, or without DequeList, the
    answers are right.
    Found by cranefuzz (round 52, FZ_DEQUE mode, seed 52001).
    Expected: [t_fun = 139], [t_list = 223], [t_pair = 13],
    [t_if = 1200], [t_let = 1040403]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Mapping.DequeList.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.

Module DequeLoopHeadCapturedUseAfterFree.
Fixpoint compose (f : nat -> nat) (l : list nat) : nat :=
  match l with
  | [] => f 1
  | t :: r => compose (fun x => f x * 3 + t) r
  end.

Fixpoint adders (fs : list (nat -> nat)) (l : list nat) : list (nat -> nat) :=
  match l with
  | [] => fs
  | t :: r => adders ((fun x => x * 3 + t) :: fs) r
  end.

Fixpoint affine (f : nat -> nat) (l : list (nat * nat)) : nat :=
  match l with
  | [] => f 1
  | (a, b) :: r => affine (fun x => f x * a + b) r
  end.

Fixpoint small_digits (s : nat) (l : list nat) : nat :=
  match l with
  | [] => s
  | t :: r => small_digits (if Nat.leb t 2 then s * 10 + t else s * 10) r
  end.

Fixpoint squares (s : nat) (l : list nat) : nat :=
  match l with
  | [] => s
  | t :: r => squares (let u := s * 10 in u * u + t) r
  end.

Definition t_fun : nat := compose (fun x => x) [1; 2; 3; 4].
Definition t_list : nat := fold_left (fun a f => f a) (adders [] [1; 2; 3; 4]) 1.
Definition t_pair : nat := affine (fun x => x) [(1, 2); (3, 4)].
Definition t_if : nat := small_digits 0 [1; 2; 3; 4].
Definition t_let : nat := squares 0 [1; 2; 3].
End DequeLoopHeadCapturedUseAfterFree.

Crane Extraction "deque_loop_head_captured_use_after_free" DequeLoopHeadCapturedUseAfterFree.
