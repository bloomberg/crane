(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The result of a member function polymorphic in types of its own, used at an
    inductive, a function, a [bool] and an [option]: a value of that type, not
    a box.
    Expected: [t1] to [t9] are 5, 8, 4, 1, false, 7, 1, 7, 7. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Module MethodOwnTypeVariableResult.
Inductive d : Type := K0 : nat -> d.
Inductive e : Type := E : e | F : nat -> e.
Inductive r3 (A : Type) : Type := R0 : r3 A | R1 : A -> r3 A.
Arguments R0 {A}. Arguments R1 {A}.
Definition choose {A : Type} (x : e) (a b : A) : A := match x with E => a | F _ => b end.
(* two variables *)
Definition pick {A B : Type} (x : e) (a : A) (b : B) (f : A -> B) : B := match x with E => f a | F _ => b end.
(* a function-valued argument at the variable *)
Definition ap {A : Type} (x : e) (f : nat -> A) : A := match x with E => f 0 | F n => f n end.
(* a polymorphic method calling another *)
Definition twice {A : Type} (x : e) (a b : A) : A := choose x (choose x a b) (choose x b a).
Definition t1 : nat := match choose E (R1 [5]) R0 with R0 => 0 | R1 [] => 1 | R1 (n :: _) => n end.
Definition t2 : nat := match pick (F 1) 3 [8;9] (fun n => [n]) with [] => 0 | n :: _ => n end.
Definition t3 : nat := match ap (F 4) (fun n => [n; n]) with [] => 0 | n :: _ => n end.
Definition t4 : nat := match twice (F 4) [1] [2] with [] => 0 | n :: _ => n end.
Definition t5 : bool := match choose E true false with true => false | false => true end.
Definition t6 : nat := choose E S pred 6.
Definition t7 : nat := let l := choose E [1;2] [3] in match l with [] => 0 | n :: _ => n end.
Definition t8 : nat := match choose E (F 7) E with E => 0 | F n => n end.
Definition t9 : nat := match choose E (Some 7) None with None => 0 | Some n => n end.
End MethodOwnTypeVariableResult.
Crane Extraction "method_own_type_variable_result" MethodOwnTypeVariableResult.
