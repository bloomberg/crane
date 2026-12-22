(** Under [Set Crane Loopify] and [Mapping.DequeList], a tail-recursive
    function whose accumulator comes before its list becomes a loop that
    binds the head by reference into the list ([const uint64_t &t =
    cur_l.front();]).  The loop updates its parameters last first, so the
    list's next value is staged in a temporary and the accumulator, which
    reads the head, is updated before the list is overwritten.  [Str.join]
    ([Utils.Strings]) is such a function.  Found by cranefuzz (round 50,
    seed 50004).
    Expected: [t_digits = 1234], [t_pairs = 123456], [t_join = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Mapping.DequeList Mapping.Std.Strings.
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.

Module DequeLoopHeadUseAfterFree.
Fixpoint digits (s : nat) (l : list nat) : nat :=
  match l with
  | [] => s
  | t :: r => digits (s * 10 + t) r
  end.

Fixpoint pairs (s : nat) (l : list (nat * nat)) : nat :=
  match l with
  | [] => s
  | (a, b) :: r => pairs (s * 100 + a * 10 + b) r
  end.

Definition t_digits : nat := digits 0 [1; 2; 3; 4].
Definition t_pairs : nat := pairs 0 [(1, 2); (3, 4); (5, 6)].
Definition t_join : nat :=
  if Str.eqb (Str.join "-"%pstring ["ab"%pstring; "cd"%pstring; "ef"%pstring]) "ab-cd-ef"%pstring then 1 else 0.
End DequeLoopHeadUseAfterFree.

Crane Extraction "deque_loop_head_use_after_free" DequeLoopHeadUseAfterFree.
