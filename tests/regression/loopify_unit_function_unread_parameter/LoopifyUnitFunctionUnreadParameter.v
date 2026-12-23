(** [Loopify]: a tail-recursive function answering [unit] whose parameter
    [b] is read only by a match whose branches are both [tt].  Dropping the
    function's trailing returns drops that match, and with it the last read
    of [b]; the loop's store to [b] is then dropped too, so the parameter is
    written unnamed and nothing assigns it.  [t = 1]. *)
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
