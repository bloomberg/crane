(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The model of randomness ([Monads.RandomModel]) against the C++: a program
    using every operation on generators is run here, in the model with the
    Mersenne Twister, and again by the extracted program, which compares.  And
    a program proved correct whatever is drawn. *)
From Corelib Require Import PrimInt63 PrimFloat PrimArray.
From Stdlib Require Import List ZArith Uint63 Lia.
From Crane Require Import Mapping.Std Mapping.NatInt Monads.ITree Monads.Random.
From Crane Require Import Monads.RandomModel Monads.RandomSpec.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Set Crane Loopify.

Module RandomModelTest.

(** [t], [n] times. *)
Fixpoint times {A} (n : nat) (t : unit -> itree randomE A) : itree randomE (list A) :=
  match n with
  | O => Ret []
  | S n => x <- t tt ;; l <- times n t ;; Ret (x :: l)
  end.

(** The numbers from 0 to [n - 1]. *)
Fixpoint fill (n : nat) (i : int) (a : array int) : array int :=
  match n with
  | O => a
  | S n => fill n (PrimInt63.add i 1) (PrimArray.set a i i)
  end.
Definition deck : array int := fill 52 0 (PrimArray.make 52 0%uint63).

Definition bit (b : bool) : int := if b then 1 else 0.

(** Two thirds of all there are, and one: nearly a third of the numbers drawn
    are not accepted. *)
Definition two_thirds : int := 6148914691236517206.

(** Some of everything, as numbers. *)
Definition sample (seed : int) : itree randomE (list int) :=
  g <- new_generator seed ;;
  other <- new_generator (PrimInt63.add seed 1) ;;
  a <- times 5 (fun _ => random_int g) ;;
  b <- times 10 (fun _ => random_below g 6) ;;
  c <- times 20 (fun _ => random_below g two_thirds) ;;
  d <- times 5 (fun _ => random_int other) ;;
  e <- times 10 (fun _ => random_between g 100 109) ;;
  f <- times 3 (fun _ => random_between g 0 9223372036854775807) ;;
  h <- times 10 (fun _ => x <- random_bool g ;; Ret (bit x)) ;;
  i <- times 10 (fun _ => x <- random_chance g 1 3 ;; Ret (bit x)) ;;
  j <- times 5 (fun _ => x <- random_float g ;; Ret (PrimFloat.normfr_mantissa (fst (PrimFloat.frshiftexp x)))) ;;
  k <- times 5 (fun _ => x <- choose g deck ;; Ret (match x with Some x => x | None => 1000%uint63 end)) ;;
  l <- shuffle g deck ;;
  m <- shuffle g l ;;
  n <- random_int g ;;
  Ret (a ++ b ++ c ++ d ++ e ++ f ++ h ++ i ++ j ++ k
         ++ [PrimArray.get l 0; PrimArray.get l 1; PrimArray.get l 25; PrimArray.get l 51;
             PrimArray.get m 0; PrimArray.get m 1; PrimArray.get m 25; PrimArray.get m 51; n]).

(** What the model says [sample] answers: the numbers of the two seeds are
    computed once. *)
Definition expected (seed : int) : list int :=
  let numbers := mt19937_64_numbers seed 400 in
  let others := mt19937_64_numbers (PrimInt63.add seed 1) 400 in
  let sequence s k := nth k (if PrimInt63.eqb s seed then numbers else others) 0%uint63 in
  match exec 5000 (sample seed) (empty_world sequence (fun _ => 0%uint63)) with
  | Some (_, l) => l
  | None => []
  end.

Definition seeds : list int := [0; 5489; 9223372036854775807]%uint63.
Definition expectations : list (int * list int) := Eval vm_compute in map (fun s => (s, expected s)) seeds.

(** The number of the first of [l] and [l'] to differ, if one does. *)
Fixpoint first_difference (n : nat) (l l' : list int) : option nat :=
  match l, l' with
  | [], [] => None
  | x :: l, x' :: l' => if PrimInt63.eqb x x' then first_difference (S n) l l' else Some n
  | _, _ => Some n
  end.

(** Run [sample] with the seed numbered [i]: [None] if it answers as the
    model. *)
Definition replay (i : nat) : itree randomE (option nat) :=
  let (seed, l) := nth i expectations (0%uint63, []) in
  l' <- sample seed ;;
  Ret (first_difference 0 l l').
Definition seed_count : nat := length expectations.
Example sampled : map (fun e => length (snd e)) expectations = [92; 92; 92].
Proof. reflexivity. Qed.

(** * A program proved correct *)

(** Two dice: the example of [RandomDefs.v]. *)
Definition roll (g : generator) : itree randomE int :=
  a <- random_between g 1 6 ;;
  b <- random_between g 1 6 ;;
  Ret (PrimInt63.add a b).

Theorem roll_correct g s w :
  source_of w g = Some s -> fair (numbers s) ->
  spec (roll g) w (fun _ x => (2 <= to_Z x <= 12)%Z).
Proof.
  intros Hs Hfair. unfold roll. apply spec_bind.
  eapply spec_weaken; [| apply (random_between_correct g 1 6 s); [ exact Hs | exact Hfair | discriminate ]].
  intros w1 a (Ha & k & ->). apply spec_bind.
  eapply spec_weaken; [| eapply random_between_correct; [ apply source_of_drew, Hs | exact Hfair | discriminate ]].
  intros w2 b (Hb & _). apply spec_ret. rewrite add_spec.
  change (to_Z 1) with 1%Z in *. change (to_Z 6) with 6%Z in *. rewrite Z.mod_small; [ lia |].
  change wB with 9223372036854775808%Z. lia.
Qed.

End RandomModelTest.

Module Scripts.
Import RandomModelTest.
Definition replay := replay.
Definition seed_count := seed_count.
End Scripts.

Crane Extraction "random_model" Scripts.
