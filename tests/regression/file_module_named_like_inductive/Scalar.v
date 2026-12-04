(** A file module whose name is [scalar]'s, capitalised; see
    [FileModuleNamedLikeInductive]. *)
From CraneTestsRegression.file_module_named_like_inductive Require Import FileModuleNamedLikeInductiveTypes.
Definition load (s : scalar) : reg := match s with SCol n => n end.
