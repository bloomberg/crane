(** Crane bug, found adding a sorter to qedb (its [Backend/Scalar.v] used
    the inductive [scalar] of [IR/Syntax.v]): when a file module is named
    like an inductive of another file ([Scalar] and [scalar]), Crane nests
    the inductive in the module's struct and emits that struct where the
    inductive falls, ahead of [using reg = ...;], which the module's
    [load] returns: [error: unknown type name 'reg'].  Renaming [Scalar.v]
    (to [Expr.v], as qedb did) compiles.  Expected: [m = 3].
    Present at d708dc4a4. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
From CraneTestsWIP.file_module_named_like_inductive Require Import FileModuleNamedLikeInductiveTypes Scalar.

Module FileModuleNamedLikeInductive.
Definition use (s : scalar) : reg := load s.
Definition m : nat := use (SCol 3).
End FileModuleNamedLikeInductive.

Crane Extraction "file_module_named_like_inductive" FileModuleNamedLikeInductive.
