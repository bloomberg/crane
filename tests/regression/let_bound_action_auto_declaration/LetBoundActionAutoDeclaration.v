(** An action named by a [let] whose C++ is a statement filling in a
    variable, as [get_line]'s and [read]'s: the name is a suspended action,
    and each use of it reads a line of its own.
    Next to [let_bound_action_performed_once].
    Expected: reads two lines, [t = 23] on "ab" and "abc". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List ZArith Uint63.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.
Local Open Scope nat_scope.

Module LetBoundActionAutoDeclaration.
Definition len (s : string) : nat := Z.to_nat (Uint63.to_Z (PrimString.length s)).

Definition t : itree ioE nat :=
  let act : itree ioE string := get_line in
  x <- act ;; y <- act ;; Ret (len x * 10 + len y).
End LetBoundActionAutoDeclaration.

Crane Extraction "let_bound_action_auto_declaration" LetBoundActionAutoDeclaration.
