(** Crane bug: compile error, "no template named 'List'".  With lists mapped to
    [std::deque], the C++ of [list_directory] still builds a [List]:
      std::deque<std::string> l = List<std::string>::nil();
    The operation's mapping spells the constructors of the list type
    out.
    Found by cranefuzz round 57 (FZ_EFF, DequeList).
    Expected: compiles; [t = 1], the folder exists. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO Mapping.Std.Dir Mapping.DequeList.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ListDirectoryDequeList.
Definition t : itree dirE nat :=
  l <- list_directory "." ;; Ret (match l with [] => 0 | _ => 1 end).
End ListDirectoryDequeList.

Crane Extraction "list_directory_deque_list" ListDirectoryDequeList.
