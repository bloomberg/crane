(** [list_directory] where the list type is written [List::list]: under
    [Set Crane Reuse] and [Set Crane SharedVariant], with [List.rev] in the
    program.  The operation's C++ names no list type of its own.
    Expected: [t = 1], the folder exists. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO Mapping.Std.Dir.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Set Crane Reuse.
Set Crane SharedVariant.
Module ListDirectoryListModuleName.
Definition t : itree dirE nat :=
  l <- list_directory "." ;;
  Ret (match rev l with [] => 0 | _ => 1 end).
End ListDirectoryListModuleName.

Crane Extraction "list_directory_list_module_name" ListDirectoryListModuleName.
