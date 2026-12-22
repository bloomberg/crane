(** [list_directory] with lists mapped to [std::deque]: the entries are put
    in the program's own list type, through [crane::push_front].
    Expected: [t = 1], the folder exists. *)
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
