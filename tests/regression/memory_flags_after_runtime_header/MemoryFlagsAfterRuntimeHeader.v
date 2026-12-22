(** [Set Crane NonAtomicRc] and [SingleThreaded] in a program that uses
    [rec], whose header includes the runtime's <crane_fn.h>: the macros the
    flags stand for are defined before every include.
    Next to [separate_memory_flags_after_runtime_header].
    Expected: [crane::rc_is_atomic] is false; [t = 3]. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List PArith.
From ITree Require Import Recursion.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.
Local Open Scope nat_scope.

Set Crane SharedVariant.
Set Crane NonAtomicRc.
Module MemoryFlagsAfterRuntimeHeader.
Inductive tree : Type := L | N (l : tree) (n : nat) (r : tree).
Fixpoint sum (t : tree) : nat := match t with L => 0 | N l n r => sum l + n + sum r end.
Definition t : itree ioE nat :=
  x <- rec (fun k : nat => match k with O => Ret 1 | S k => call k end) 1 ;;
  Ret (x + sum (N L 2 L)).
End MemoryFlagsAfterRuntimeHeader.

Crane Extraction "memory_flags_after_runtime_header" MemoryFlagsAfterRuntimeHeader.
