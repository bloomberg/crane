(** Separate extraction with [Set Crane SharedVariant] and [NonAtomicRc]: the
    header of a file that uses [rec] includes a runtime header, and defines
    the flag's macro before it, as the headers of the other files do, so
    every unit agrees on the layout of [positive].
    Next to [memory_flags_after_runtime_header].
    Expected: [t = 2]. *)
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
Module SeparateMemoryFlagsAfterRuntimeHeader.
Definition t : itree ioE nat :=
  _ <- rec (fun k : nat => match k with O => Ret 1 | S k => call k end) 1 ;;
  Ret (match Pos.of_nat 10 with xH => 1 | xO _ => 2 | xI _ => 3 end).
End SeparateMemoryFlagsAfterRuntimeHeader.

Crane Separate Extraction SeparateMemoryFlagsAfterRuntimeHeader.
