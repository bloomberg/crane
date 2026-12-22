(** Crane bug: compile error, "expected '(' for function-style cast or type
    construction".  With [Set Crane Reuse] and [Set Crane SharedVariant], and
    [List.rev] in the program, the list type is [List::list], and the C++ of [list_directory] still says
    [List<std::string>]:
      List::list<std::string> l = List<std::string>::nil();
    Under separate extraction the type is [Datatypes::List], and it fails in the
    same way without a function of [List].
    Found by cranefuzz round 57 (FZ_EFF).
    Expected: compiles; [t = 1], the folder exists. *)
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
