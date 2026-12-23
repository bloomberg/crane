(** Under [BoxedFields], [f] is a member function of [d] and runs on a frame
    stack: the frame for the work left after the inner call of [f x (f x a)]
    keeps the address of the list's element, [&crane::unbox(x)], not that of
    the cell it is stored in.
    Next to [loopify_boxed_rose_fold].
    Found by cranefuzz (FZ_ADT).
    Expected: compiles; [t = 5]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane BoxedFields.
Module BoxedFieldsMethodFrameElement.
Inductive e : Type := E : e | F : nat -> e.
Inductive d : Type := K0 : d | K1 : list d -> d.

Fixpoint f (t : d) (a : nat) {struct t} : nat :=
  match t with
  | K0 => S a
  | K1 l => match l with x :: _ => f x (f x a) | [] => a end
  end.

Definition t : nat := f (K1 [K0]) 3.
End BoxedFieldsMethodFrameElement.

Crane Extraction "boxed_fields_method_frame_element" BoxedFieldsMethodFrameElement.
