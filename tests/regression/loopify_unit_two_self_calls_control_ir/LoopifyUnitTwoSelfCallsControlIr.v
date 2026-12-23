(** [Loopify] under [CRANE_CHECK_IR=1]: a function answering [unit] calls
    itself twice, the second time in tail position.  The first call's value,
    of unit type, is run as a discarded statement, where no machine resumes:
    it stays an ordinary recursive call, and the function is a tail loop on
    the second call.  The discarded call is generated without a [return]
    after it.  [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.

Set Crane Loopify.
Module LoopifyUnitTwoSelfCallsControlIr.
Fixpoint p (n : nat) : unit :=
  match n with
  | O => tt
  | S k => match p k with tt => p k end
  end.

Definition t : nat := match p 2 with tt => 1 end.
End LoopifyUnitTwoSelfCallsControlIr.

Crane Extraction "loopify_unit_two_self_calls_control_ir" LoopifyUnitTwoSelfCallsControlIr.
