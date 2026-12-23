(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Member functions of [d] whose parameters and results hold [d A] and
    [d (d A)] inside an [option], a [list], a pair and a function.
    Expected: [t1] is 4, [t2] is 5, [t3] is 10. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Module MethodSignatureNestedInContainers.
Inductive e : Type := E : e | F : nat -> e.
Inductive d (A : Type) : Type := Nil : d A | Cons : A -> d A -> d A | Opt : option (d A) -> list (d A) -> d A.
Arguments Nil {A}. Arguments Cons {A}. Arguments Opt {A}.
Definition hd {A : Type} (x : A) (t : d A) : A := match t with Cons a _ => a | _ => x end.
Definition wrap {A : Type} (t : d A) : d (d A) := Cons t Nil.
Definition both {A : Type} (t : d A) (o : option (d (d A))) (l : list (d A)) (f : d A -> d (d A)) : option (d (d A)) * list (d A) :=
  (match o with Some x => Some x | None => Some (f t) end, t :: l).
Definition kids {A : Type} (t : d A) : list (d A) := match t with Cons _ r => [r] | Opt (Some x) l => x :: l | Opt None l => l | Nil => [] end.
Definition first {A : Type} (t : d A) : option (d (d A)) := match kids t with x :: _ => Some (wrap x) | [] => None end.
Definition mk : d nat := Opt (Some (Cons 4 Nil)) [Cons 5 Nil].
Definition h2 (t : d (d nat)) : nat := hd 0 (hd Nil t).
Definition t1 : nat := match first mk with Some x => h2 x | None => 0 end.
Definition t2 : nat := match both mk None [Cons 7 Nil; Nil] wrap with (Some n, l) => length l + length (kids (hd Nil n)) | _ => 0 end.
Definition t3 : nat := match both (Cons 1 Nil) (Some (wrap (Cons 9 Nil))) [] wrap with (Some n, l) => h2 n + length l | _ => 0 end.
End MethodSignatureNestedInContainers.
Crane Extraction "method_signature_nested_in_containers" MethodSignatureNestedInContainers.
