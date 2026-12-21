(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Program arguments (flavor-independent): what follows the program's name on
   the command line.

<<
   Definition main : itree (argsE +' consoleE) unit :=
     arguments <- get_arguments ;;
     print_endline (PrimString.cat "hello, " (hd "world" arguments)).
>>

   The [int main(int argc, char **argv)] that Crane makes for a monadic
   [main] records them.  Where the C++ has a [main] of its own, that has to,
   by [crane::arguments.assign(argv, argv + argc)] ([crane_args.h]); without
   it there are none.

   They do not change while the program runs.  They are bytes the user chose,
   and any other program can see them, so they are no place for a password
   (CWE-214).

   [Model/Args.v] says what each operation does to a pure model.

   Contains the effect inductive and the operations.  Flavor files ([Mapping/Std/Args.v],
   [Mapping/BDE/Args.v]) re-export this module and add the extraction mappings.
*)
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.

(** The command line. *)
Inductive argsE : Type -> Type :=
(** The arguments, in order, without the program's name. *)
| GetArguments : argsE (list string)
(** The name the program was started by. *)
| ProgramName : argsE string.

(** The arguments, in order, without the program's name. *)
Definition get_arguments {E} `{argsE -< E} : itree E (list string) := embed GetArguments.
(** The name the program was started by, a path to it as a rule; whoever
    starts it can give it any.  Empty if there is none. *)
Definition program_name {E} `{argsE -< E} : itree E string := embed ProgramName.

(** How Crane knows that [main] has to record them. *)
Register get_arguments as crane.args.get_arguments.
