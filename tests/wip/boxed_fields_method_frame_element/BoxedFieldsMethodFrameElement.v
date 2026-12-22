(** Crane bug: compile error, "cannot initialize a member subobject of type
    'const d *' with an rvalue of type 'const crane::field<d> *'".  Under
    [BoxedFields], [f] is a member function of [d] and runs on a frame stack;
    the frame for the work left after the inner call of [f x (f x a)] saves
    the address of the list's element as it is stored, boxed:
      _stack.emplace_back(_after_first_f{&x});
      _stack.emplace_back(_call{&crane::unbox(x), ..});
    where the call's own frame unboxes it.  The type [e] must come first:
    without it [f] is a function outside [d], and compiles.
    Next to [loopify_boxed_rose_fold], which unboxes and lacks the [&].
    Found by cranefuzz round 55 (FZ_ADT).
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
