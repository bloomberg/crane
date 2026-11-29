(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A unary [nat] literal, [3001], inside a function body and inside a
    lambda.  {!Cpp_passes.Depth} splits the thousand nested [Nat::nat::s]
    calls into bindings of 32; [single_uses], which runs after it, inlined
    each binding into the next one and rebuilt the 3001-deep expression:
    clang reported "stack nearly exhausted" ([-Wstack-exhausted]) and
    crashed.  Found by Ephyra round 32 (FZ_RANK2, no [nat] mapping). *)

From Crane Require Extraction.

Module DeepLiteralSingleUse.
  Definition sm (A : Type) : Type := nat -> A * nat.
  Definition mm (X : Type) (m : sm X) : sm X := fun s => m (Nat.modulo (S s) 3001).
  Definition f (s : nat) : nat := Nat.modulo (S s) 3001.
  Definition t_1 : nat := snd (mm nat (fun s => (s, s)) 3002).
  Definition t_2 : nat := f 3003.
End DeepLiteralSingleUse.

Crane Extraction "deep_literal_single_use" DeepLiteralSingleUse.
