(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [g] fails with
      Crane IR check (moved value read): in g, a is read after it is moved
    Under [Set Crane Loopify] [g] is a loop over an explicit stack, and its
    even branch moves the parameter [a] into a closure ([a = std::move(a)]).
    That branch makes no further call and [g] calls itself once elsewhere,
    so no iteration that reads [a] follows: the check, which sees a loop,
    takes the move for one before a read.  With two recursive calls Crane
    makes no such move, and without the check the C++ is right.
    It takes the other closure, whose local fixpoint reads [l], and the
    recursive call as the argument of a local fixpoint: with either gone it
    passes.
    Found by cranefuzz (round 53, FZ_LIB FZ_GMP mode, seed 53106).
    Expected: extracts; [t = 16]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.

Module LoopBranchClosureMoveCheck.
Definition hd_or {A : Type} (d : A) (l : list A) : A :=
  match l with [] => d | x :: _ => x end.

Fixpoint g (l a : list nat) : nat :=
  match l with
  | [] => 7
  | h :: r =>
    if Nat.even h then
      hd_or (fun k : nat => k)
        [(fun y : nat => y + length a * 5 + 5);
         (fun y : nat =>
            let fix go (m : list nat) (acc : nat) {struct m} : nat :=
              match m with [] => acc | _ :: m' => go m' acc end
            in go l y)] 1
    else
      let fix go2 (m : list nat) (acc : nat) {struct m} : nat :=
        match m with [] => acc | _ :: m' => go2 m' acc end
      in go2 [] (g r a)
  end.

Definition t : nat := g [1; 3; 2; 5] [7; 8].
End LoopBranchClosureMoveCheck.

Crane Extraction "loop_branch_closure_move_check" LoopBranchClosureMoveCheck.
