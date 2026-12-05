(** An instruction carrying an operator; see [SepExtLoopifyUnrequestedInductive]. *)
From CraneTestsWIP.sep_ext_loopify_unrequested_inductive Require Import SepExtLoopifyOps.
Inductive instr := IA : op -> instr.
