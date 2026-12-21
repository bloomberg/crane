(** Regression, the alias variant of [sep_ext_loopify_unrequested_inductive]:
    under [Crane Separate Extraction] with [Set Crane Loopify], [compile]'s
    frames store the fields of [Node], typed [opa] and [box opa], and write
    them at what the alias unfolds to, [op] and [box op].  Nothing in the
    unit's terms names [op] (only [opa], and only in the constructors'
    declarations), so its name was never planned and extraction stopped
    with [Anomaly "Crane: a declaration names the inductive type head of
    (...SepExtAliasFieldOps.op, 0), which resolving it did not ask for."].
    Fixed by planning the names of a pattern's constructor argument types
    and of what every type alias the unit names unfolds to
    (Files.plan_referenced_names). *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From CraneTestsRegression.sep_ext_loopify_alias_field Require Import SepExtAliasFieldOps SepExtAliasFieldTree SepExtAliasFieldInstr.

Module SepExtLoopifyAliasField.

Fixpoint compile (t : tree) : list instr :=
  match t with
  | Leaf => nil
  | Node o b l r => app (compile l) (cons (IA o b) (compile r))
  end.

Definition m : nat := length (compile (Node OpAdd (Box _ (OpSub : opa)) Leaf Leaf)).

End SepExtLoopifyAliasField.

Set Crane Loopify.
Crane Separate Extraction SepExtLoopifyAliasField.
