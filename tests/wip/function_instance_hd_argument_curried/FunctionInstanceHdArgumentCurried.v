(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: with [ap] and [hd] both at a function type, the list's
    element [fun y => y] takes a curried [y], a [crane::fn] answering a
    [crane::fn], and its expansion calls it with both arguments at once,
    [y(_ec0, _ec1)]: "no matching function for call".
    Under [CRANE_CHECK_IR], extraction fails instead:

      Crane IR check (variable read binder type)

    Next to [function_instance_hd_result_applied].
    Found by cranefuzz (FZ_ADT).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module FunctionInstanceHdArgumentCurried.

Definition ap {A : Type} (a : A) (n : nat) (f : A -> A) : A := f a.

Definition g (b : bool) : nat -> bool :=
  ap (A := nat -> bool) (fun _ => b) 1
    (ap (A := (nat -> bool) -> (nat -> bool)) (fun y => y) 1
      (hd (fun y => y) [fun y : (nat -> bool) -> (nat -> bool) => y])).

Definition t : nat := if g true 4 then 1 else 0.

End FunctionInstanceHdArgumentCurried.

Crane Extraction "function_instance_hd_argument_curried" FunctionInstanceHdArgumentCurried.
