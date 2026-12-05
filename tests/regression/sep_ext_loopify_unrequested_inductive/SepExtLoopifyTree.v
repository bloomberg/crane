(** A tree carrying operators; see [SepExtLoopifyUnrequestedInductive]. *)
From CraneTestsRegression.sep_ext_loopify_unrequested_inductive Require Import SepExtLoopifyOps.
Inductive tree := Leaf | Node : op -> tree -> tree -> tree.
