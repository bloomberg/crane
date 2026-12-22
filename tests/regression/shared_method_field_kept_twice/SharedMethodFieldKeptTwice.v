(** Under [SharedVariant] alone, [f] is a member function of [d] that builds
    its cell front to back and puts the list field [b] in it twice: each is
    held in a [crane::shared_box], as the field is declared.  The type [e]
    comes first so that [f] is a member function.
    Expected: [t = 21]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane SharedVariant.
Module SharedMethodFieldKeptTwice.
Inductive e : Type := E : e | F : nat -> e.
Inductive d : Type := K : d | L : list d -> list d -> d -> d.

Fixpoint f (t : d) : d :=
  match t with
  | K => K
  | L _ b c => L (K :: b) b (f c)
  end.

Definition t : nat :=
  match f (L [] [K] K) with
  | K => 0
  | L a b _ => List.length a * 10 + List.length b
  end.
End SharedMethodFieldKeptTwice.

Crane Extraction "shared_method_field_kept_twice" SharedMethodFieldKeptTwice.
