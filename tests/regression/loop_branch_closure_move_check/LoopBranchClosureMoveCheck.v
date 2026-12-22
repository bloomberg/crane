(** A move of a loop invariant into a closure on a frame machine's final
    path passes [CRANE_CHECK_IR].  Under [Set Crane Loopify] [g] is a loop
    over an explicit stack with [a] a loop invariant; its even branch pushes
    no call frame and moves [a] into a closure ([a = std::move(a)]), the
    last use of [a].  The move check finds that final path although the
    move is a closure capture and the other closure takes the address of
    its own local fixpoint's parameter.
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
