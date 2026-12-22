(** Crane bug: wrong answer under separate extraction with [Set Crane
    SharedVariant] and [NonAtomicRc] (or [SingleThreaded]).  The header of a
    file that uses [rec] includes a runtime header before it defines the macro
    of the flag (memory_flags_after_runtime_header), and the headers of the
    other files do not:
      #include <crane_fn.h>
      ..
      #define CRANE_NON_ATOMIC_RC 1
    So [positive] is a [crane::rc_shared::shared_variant] in this unit and a
    [crane::rc_local::shared_variant] in the others, and a value one unit
    builds is misread by the other.  It may also end in an uncaught
    [std::bad_variant_access]; which one depends on the order of
    linking.
    Found by cranefuzz round 57 (FZ_EFF, FZ_SEP).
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
