(** Crane bug: compile error, "no viable conversion from
    'shared_ptr<List<d>>' to 'crane::shared_box<List<d>>'".  Under
    [SharedVariant] alone, [f] is a member function of [d] that builds its cell
    front to back and puts the list field [b] in it twice.  The cell boxes it
    with [std::make_shared] where [SharedVariant] stores a [crane::shared_box].
    Probably one cause with [loopify_shared_field_kept_and_captured], which
    needs [Loopify] and a closure; here neither.  The type [e] must come first,
    which makes [f] a member function; outside [d] it needs [Loopify].
    Found by cranefuzz round 56 (FZ_ADT).
    Expected: compiles; [t = 21]. *)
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
