(** Crane bug: compile error, "no matching function for call to object of type
    '(lambda ..)'": no known conversion from [crane::obj] to [uint64_t].  The
    polymorphic [f] calls its argument [a : A -> nat] on the head of an indexed
    vector.  The vector is built at [crane::obj], and the head passed as is:
      return a(vec<crane::obj>::vcons(0, da, ..).vhd(0));
    With the head bound by a [let], returned, or at [nat] in place of [A], it
    compiles.  It also does without the type [e]: [vhd] is then a function
    outside [vec], not a member, and is called at [A].
    Found by cranefuzz round 56 (FZ_MORE, FZ_GMP).
    Expected: compiles; [t = 4]. *)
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
