(** Regression, found switching qedb's engine to [Crane Separate
    Extraction]: with [Set Crane Loopify] on, separate extraction of a
    loopified function that moves an [op] from one inductive ([tree], in
    its own file) into another ([instr], in another file) stopped with
    [Anomaly "Crane: a declaration names the inductive type head of
    (...SepExtLoopifyOps.op, 0), which resolving it did not ask for."]
    (src/unit_plan/cpp_names.ml).  The names a unit refers to are planned
    from its Core terms and types (Files.plan_referenced_names); a pattern
    variable carries no type there, so [op], the type of [Node]'s field, was
    named nowhere, but [compile]'s loop frame stores that field and writes
    its type.  In qedb the trigger was [Backend/Expr.v]'s [compile_scalar]
    ([SBinary]'s operator goes into [IArith]).  Fixed by planning the names
    of a pattern's constructor argument types; [sep_ext_loopify_alias_field]
    covers a field typed by an alias. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From CraneTestsRegression.sep_ext_loopify_unrequested_inductive Require Import SepExtLoopifyOps SepExtLoopifyTree SepExtLoopifyInstr.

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
