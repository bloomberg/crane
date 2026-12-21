(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Regression test for block template (%result) type inference.

   Verifies that %result expansion emits the correct C++ type declaration
   for non-string return types: unsigned int (nat), bool, and mixed.
*)
From Crane Require Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
From Stdlib Require List.
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
Import Crane.Mapping.Descriptor Crane.Mapping.Cpp.
Import PrimString.PStringNotations.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Local Open Scope pstring_scope.

(** Block templates returning non-string types. *)

Axiom read_nat : forall {E} `{consoleE -< E}, itree E nat.
#[global] Instance read_nat_mapping : OperationMapping (Ref (@read_nat)) :=
  effect_cpp [] []
    (WithBody "" "std::cin >> %result").

Axiom is_positive : forall {E} `{consoleE -< E}, nat -> itree E bool.
#[global] Instance is_positive_mapping : OperationMapping (Ref (@is_positive)) :=
  effect_cpp [] ["x0"]
    (WithBody "" "%result = (%arg(x0) > 0u)").

Axiom parse_nat : forall {E} `{consoleE -< E}, string -> itree E nat.
#[global] Instance parse_nat_mapping : OperationMapping (Ref (@parse_nat)) :=
  effect_cpp [] ["x0"]
    (WithBody "" "%result = static_cast<unsigned int>(std::stoul(%arg(x0)))").

Module BlockTemplateTypes.

  (** %result inferred as [unsigned int]. *)
  Definition test_read_nat : itree ioE nat :=
    n <- read_nat ;;
    Ret (n + 1).

  (** %result inferred as [bool], with [unsigned int] in same scope. *)
  Definition test_is_positive : itree ioE string :=
    n <- read_nat ;;
    b <- is_positive n ;;
    Ret (if b then "positive" else "zero").

  (** %result inferred as [unsigned int] from [string] argument.
      Tests %a0 and %result together with nat return type. *)
  Definition test_parse_nat : itree ioE nat :=
    s <- get_line ;;
    n <- parse_nat s ;;
    Ret (n + 2).

  (** Three different block template types in one function:
      [std::string] (get_line), [unsigned int] (read_nat), [bool] (is_positive). *)
  Definition test_mixed : itree ioE string :=
    name <- get_line ;;
    n <- read_nat ;;
    b <- is_positive n ;;
    Ret (cat name (if b then " wins" else " loses")).

  (** Two [unsigned int] block templates with arithmetic on results. *)
  Definition test_nat_arith : itree ioE nat :=
    a <- read_nat ;;
    b <- read_nat ;;
    Ret (a + b).

End BlockTemplateTypes.

Crane Extraction "block_template_types" BlockTemplateTypes.
