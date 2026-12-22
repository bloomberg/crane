(** Crane bug: [Set Crane NonAtomicRc] and [SingleThreaded] have no effect in a
    program that uses [rec].  The header includes <crane_fn.h>, which brings in
    shared_block.h, before it defines the macro the flag stands for:
      #include <crane_fn.h>
      ..
      #define CRANE_NON_ATOMIC_RC 1
    so reference counts stay atomic ([crane::rc_is_atomic]).  Without [rec]
    the macro comes first.  Under separate extraction the units disagree, and
    answers are wrong (separate_memory_flags_after_runtime_header).
    Found by cranefuzz round 57 (FZ_EFF, FZ_SEP).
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
