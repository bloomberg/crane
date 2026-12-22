(** Crane bug: compile error, "declaration of variable 'act' with deduced type
    'auto' requires an initializer".  An action named by a [let] whose C++ is a
    statement that fills in a variable, as [get_line] and [read]:
      auto act;
      std::getline(std::cin, act);
    Besides, the line is read once, where it is named
    (let_bound_action_performed_once).
    Found by cranefuzz round 57 (FZ_EFF).
    Expected: compiles; reads two lines, [t = 23] on "ab" and "abc". *)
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
