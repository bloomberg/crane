(** Crane bug, found switching qedb's engine to [Crane Separate
    Extraction]: with [Set Crane Loopify] on, separate extraction of a
    loopified function that moves an [op] from one inductive ([tree], in
    its own file) into another ([instr], in another file) stops with
    [Anomaly "Crane: a declaration names the inductive type head of
    (...SepExtLoopifyOps.op, 0), which resolving it did not ask for."]
    (src/unit_plan/cpp_names.ml).  Without [Set Crane Loopify], or with
    single-file [Crane Extraction], it extracts; it happens whether or not
    this file requires the [op] file (it does here, for [m]).  In qedb the trigger is
    [Backend/Expr.v]'s [compile_scalar] ([SBinary]'s operator goes into
    [IArith]).  Expected: extraction succeeds and [m = 1].  The dune rules
    must list the generated files once extraction works.
    Present at 90f453d2a. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
From CraneTestsWIP.sep_ext_loopify_unrequested_inductive Require Import SepExtLoopifyOps SepExtLoopifyTree SepExtLoopifyInstr.

Module SepExtLoopifyUnrequestedInductive.

Fixpoint compile (t : tree) : list instr :=
  match t with
  | Leaf => nil
  | Node o l r => app (compile l) (cons (IA o) (compile r))
  end.

Definition m : nat := length (compile (Node OpAdd Leaf Leaf)).

End SepExtLoopifyUnrequestedInductive.

Set Crane Loopify.
Crane Separate Extraction SepExtLoopifyUnrequestedInductive.
