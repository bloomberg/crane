(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Program arguments ([Mapping.Std.Args]) in a [main] that is in a module, which
    the C++ [main] is written around. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO Mapping.Std.Args.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Module ArgsTest.

(** Named as the C++ [main]'s own parameters are. *)
Definition count (argc : list string) : nat := length argc.

Definition main : itree (argsE +' consoleE) unit :=
  name <- program_name ;;
  argv <- get_arguments ;;
  print (if PrimInt63.eqb (PrimString.length name) 0 then "no name " else "named ")%pstring ;;
  print_endline (string_of_nat (count argv)).

End ArgsTest.

Crane Extraction "args" ArgsTest.
