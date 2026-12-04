(** A file module whose name is the record [point]'s, capitalised; see
    [FileModuleNamedLikeInductive]. *)
From CraneTestsRegression.file_module_named_like_inductive Require Import FileModuleNamedLikeInductiveTypes.
Definition getx (p : point) : nat := px p.
Definition sum (a b : nat) : nat := a + b.
