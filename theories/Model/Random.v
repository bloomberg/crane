(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   A pure model of randomness, to prove programs using it correct.

   A source of random numbers is a sequence of them, and how many were drawn.
   Which numbers they are is up to the [world], so a theorem about every world
   is one about whatever may be drawn.  [mt19937_64] is the sequence the
   generators have in C++, for running a program in the model.

   The model says nothing of how likely numbers are: that the C++ draws each
   [int] as often is taken for granted, and [Model/RandomSpec.v] proves what follows
   for a number in a range.

   [Model/Spec.v] runs a program in the model, and [Model/RandomSpec.v] has the rules to
   prove programs correct with.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List NArith ZArith PString.
From Crane Require Import Monad.ITree Effect.Random.
From Crane Require Export Model.Base.
Import ListNotations.
Local Abbreviation length := List.length.

(** * Worlds *)

(** A source: the numbers it gives, and how many it gave. *)
Record source : Set := { numbers : nat -> int; drawn : nat }.

(** The number [k] draws from now. *)
Definition upcoming (s : source) (k : nat) : int := numbers s (drawn s + k).
(** [s] after [k] draws. *)
Definition after (s : source) (k : nat) : source := {| numbers := numbers s; drawn := drawn s + k |}.

(** The numbers of the generator of each seed, those there are, and the
    system. *)
Record world : Set := {
  sequence : int -> nat -> int;
  generators : list source;
  system : source
}.

(** No generators yet. *)
Definition empty_world (sequence : int -> nat -> int) (system : nat -> int) : world :=
  {| sequence := sequence; generators := []; system := {| numbers := system; drawn := 0 |} |}.

(** The source that a generator is. *)
Definition source_of (w : world) (g : generator) : option source :=
  let (number) := g in nth_error (generators w) number.
Definition set_source (g : generator) (s : source) (w : world) : world :=
  let (number) := g in {| sequence := sequence w; generators := replace number s (generators w); system := system w |}.
Definition set_system (s : source) (w : world) : world :=
  {| sequence := sequence w; generators := generators w; system := s |}.

(** * What the events do *)

Definition perform_randomE {T} (e : randomE T) (w : world) : world * T :=
  match e in randomE T return world * T with
  | NewGenerator seed =>
    ({| sequence := sequence w; generators := generators w ++ [{| numbers := sequence w seed; drawn := 0 |}]; system := system w |},
     model_generator (length (generators w)))
  | RandomInt g =>
    match source_of w g with
    | Some s => (set_source g (after s 1) w, upcoming s 0)
    | None => (w, 0%uint63)
    end
  | SystemInt => (set_system (after (system w) 1) w, upcoming (system w) 0)
  | SystemBytes n =>
    let count := read_count n in
    (set_system (after (system w) count) w,
     of_list (map (fun k => PrimInt63.land (upcoming (system w) k) 255) (seq 0 count)))
  end.
#[export] Instance randomE_model : Modelled world randomE := total (@perform_randomE).

(** * The generator of the C++ *)

(** The 64-bit Mersenne Twister, as the C++ standard defines
    [std::mt19937_64]. *)
Module Twister.
Local Open Scope N_scope.

Definition bits64 (x : N) : N := N.land x 0xFFFFFFFFFFFFFFFF.

(** The 312 words before the first number, made from the seed. *)
Fixpoint seeding (count : nat) (i x : N) : list N :=
  match count with
  | O => []
  | S count => x :: seeding count (i + 1) (bits64 (6364136223846793005 * N.lxor x (N.shiftr x 62) + (i + 1)))
  end.

(** The word that follows 312 others. *)
Definition next_word (l : list N) : N :=
  let y := N.lor (N.land (nth 0 l 0) 0xFFFFFFFF80000000) (N.land (nth 1 l 0) 0x7FFFFFFF) in
  N.lxor (N.lxor (nth 156 l 0) (N.shiftr y 1)) (if N.odd y then 0xB5026F5AA96619E9 else 0).

(** The number made of a word, without its last bit. *)
Definition number (z : N) : int :=
  let z := N.lxor z (N.land (N.shiftr z 29) 0x5555555555555555) in
  let z := N.lxor z (N.land (bits64 (N.shiftl z 17)) 0x71D67FFFEDA60000) in
  let z := N.lxor z (N.land (bits64 (N.shiftl z 37)) 0xFFF7EEE000000000) in
  let z := N.lxor z (N.shiftr z 43) in
  Uint63.of_Z (Z.of_N (N.shiftr z 1)).

Fixpoint numbers_from (count : nat) (l : list N) : list int :=
  match count with
  | O => []
  | S count => let x := next_word l in number x :: numbers_from count (tl l ++ [x])
  end.
End Twister.

(** The first [count] numbers of [std::mt19937_64] with this seed. *)
Definition mt19937_64_numbers (seed : int) (count : nat) : list int :=
  Twister.numbers_from count (Twister.seeding 312 0 (Z.to_N (Uint63.to_Z seed))).
(** All of them, each computed from the start: [mt19937_64_numbers] once is
    quicker than this often. *)
Definition mt19937_64 (seed : int) (k : nat) : int := nth k (mt19937_64_numbers seed (S k)) 0%uint63.
