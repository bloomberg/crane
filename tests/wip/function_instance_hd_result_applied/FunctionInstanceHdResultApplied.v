(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: [h] at a type of functions on functions answers a flat
    closure, [crane::fn<bool(crane::fn<bool(crane::fn<..>, uint64_t)>, ..)>],
    called with all its arguments; the first of them, [fun y => y], is
    generated curried, [[](crane::fn<bool(uint64_t)> y) { return y; }], where
    the closure takes it flat: "no matching function for call".  Passes
    [CRANE_CHECK_IR].
    Next to [function_instance_hd_argument_curried].
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module FunctionInstanceHdResultApplied.

Definition h {A : Type} (l : list A) (d : A) : A :=
  match l with x :: _ => x | [] => d end.

Definition g (l : list (((nat -> bool) -> (nat -> bool)) -> ((nat -> bool) -> (nat -> bool)))) (b : bool)
  : nat -> bool :=
  h l (fun y => y) (fun y => y) (fun _ => b).

Definition t : nat := if g [fun y : (nat -> bool) -> (nat -> bool) => y] true 4 then 1 else 0.

End FunctionInstanceHdResultApplied.

Crane Extraction "function_instance_hd_result_applied" FunctionInstanceHdResultApplied.
