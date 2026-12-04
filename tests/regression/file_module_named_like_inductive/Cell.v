(** A file module whose name is [cell]'s, capitalised, with an alias of its
    own; see [FileModuleNamedLikeInductive]. *)
From CraneTestsRegression.file_module_named_like_inductive Require Import FileModuleNamedLikeInductiveTypes.
Definition idx := nat.
Definition get (c : cell) : idx := match c with Cell n => n end.
