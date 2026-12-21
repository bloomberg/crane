(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A rank-3 parameter given a function whose argument's results are
    observed by a method of the inductive they are ([ob_two], a method of
    [two]).  Expected: the value vm_compute gives.  Actual: "no matching member function for call
    to 'ob_two'".  Fails on main 365a475ea too.  Found by Ephyra round 32
    (FZ_RANK2). *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List ZArith NArith Ascii Strings.String Sumbool Compare_dec.
Import ListNotations.
Local Open Scope nat_scope.
Infix "mod" := Nat.modulo (at level 40, no associativity).
Infix "/" := Nat.div.

Module Rank3MethodObserver.
  Inductive tree : Type := Leaf : tree | Node : tree -> nat -> tree -> tree.
  Inductive two (A : Type) : Type := Two : A -> A -> two A.
  Arguments Two {A}.
  Definition b2n (b : bool) : nat := if b then 1 else 0.
  Definition ob_list {A : Type} (f : A -> nat) (l : list A) : nat := fold_left (fun a x => (a * 3 + f x + 1) mod 10007) l 1.
  Definition ob_two {A : Type} (f : A -> nat) (t : two A) : nat := match t with Two x y => (f x * 5 + f y) mod 10007 end.
  Definition ntr (F G : Type -> Type) : Type := forall X, F X -> G X.
  Definition nt2 : ntr two two := fun X a => match a with Two x y => Two y x end.
  Definition nt3 : forall X : Type, two X -> two X := fun _ a => match a with Two x y => Two y x end.
  Definition use_two_two (h : ntr two two) : nat := (ob_list (ob_two (fun l => fold_left Nat.add l 0)) (map (h (list nat)) [(Two [5; 5] [5; 5]); (Two [5; 5] [5; 5])]) * 3 + ob_two (fun p => fst p + b2n (snd p)) (h (prod nat bool) (Two (7, false) (7, false)))) mod 10007.
  Definition rank3_8 (k : (forall X, two X -> two X) -> nat) : nat := (k (fun X => nt3 X) * 7 + k nt2) mod 10007.
  Definition t_2 : nat := (rank3_8 use_two_two) mod 10007.
End Rank3MethodObserver.

Crane Extraction "rank3_method_observer" Rank3MethodObserver.
