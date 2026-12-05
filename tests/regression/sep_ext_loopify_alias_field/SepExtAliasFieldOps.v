(** The operator type, an alias of it, and a box; see [SepExtLoopifyAliasField]. *)
Inductive op := OpAdd | OpSub.
Definition opa := op.
Inductive box (A : Type) := Box : A -> box A.
