(** Crane bug: compile error, "use of undeclared identifier 'b'".  [Loopify]; a
    tail-recursive function answers [unit], and its parameter [b] is only read
    by a match whose branches are both [tt].  The match goes, and with it the
    parameter's name, but the loop still assigns it:
      void p(uint64_t n, bool) { while (n != 0) { --n; b = Nat::even(n); } }
    Answering a [nat] it compiles.
    Found by cranefuzz round 58 (FZ_EFF, FZ_CENSUS).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.

Set Crane Loopify.
Module LoopifyUnitFunctionUnreadParameter.
Fixpoint p (n : nat) (b : bool) : unit :=
  match n with
  | O => if b then tt else tt
  | S k => p k (Nat.even k)
  end.

Definition t : nat := match p 2 true with tt => 1 end.
End LoopifyUnitFunctionUnreadParameter.

Crane Extraction "loopify_unit_function_unread_parameter" LoopifyUnitFunctionUnreadParameter.
