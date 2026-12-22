(** A polymorphic [f] calls its argument [a : A -> nat] on the head of an
    indexed vector: the vector is built at [A], the parameter's type, and not
    at [crane::obj].  The type [e] is there so that [vhd] is a member of
    [vec].
    Expected: [t = 4]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.

Module PolyClosureArgIndexedHead.
Inductive vec (A : Type) : nat -> Type :=
  | vnil : vec A 0
  | vcons : forall n, A -> vec A n -> vec A (S n).
Arguments vnil {A}.
Arguments vcons {A n}.

Definition vhd {A : Type} {n : nat} (v : vec A (S n)) : A :=
  match v with vcons x _ => x end.

Inductive e : Type := E : e | F : nat -> e.

Definition f {A : Type} (da : A) (a : A -> nat) : nat := a (vhd (vcons da vnil)).

Definition t : nat := f 3 S.
End PolyClosureArgIndexedHead.

Crane Extraction "poly_closure_arg_indexed_head" PolyClosureArgIndexedHead.
