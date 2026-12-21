(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Randomness effects (flavor-independent).

   There are two sources of random numbers:

   - A [generator] gives numbers that look random but follow from its seed:
     [new_generator 42] gives the same ones in every run and on every machine,
     so that a simulation or a test can be repeated, and [system_generator]
     others each time.  It is for simulations, tests, games and sampling.
   - The system ([system_int], [system_below], [system_bytes]) gives numbers
     nobody can foretell, and slower.  It is for passwords, keys and tokens.

<<
   (* Two dice. *)
   Definition roll (g : generator) : itree randomE int :=
     a <- random_between g 1 6 ;;
     b <- random_between g 1 6 ;;
     Ret (PrimInt63.add a b).
>>

   Numbers in a range are uniform: none is more likely than another, as the
   first ones are when a big number is reduced modulo the size of the range.
   ([Model/RandomSpec.v] proves it.)

   Copies of a [generator] are the same one: a number drawn from one copy is
   gone for all.  It is not for two threads at a time; give each its own.

   Security note: who sees a few hundred numbers of a [generator] can compute
   all that follow, and there are only as many generators as seeds (CWE-338).
   Never use one for a secret.  How good the system's numbers are is the C++
   library's matter: libc++ and libstdc++ take them from the operating system
   or the processor.

   [Model/Random.v] says what each operation does to a pure model, and
   [Model/RandomSpec.v] has the rules to prove programs correct in it.

   Contains the effect inductive, the operations, and the C++ that performs
   them, for the library in either namespace.  Flavor files ([Mapping/Std/Random.v],
   [Mapping/BDE/Random.v]) re-export this module and add the extraction mappings.
*)
From Corelib Require Import PrimInt63 PrimString PrimFloat PrimArray.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.
Import ITreeNotations.
Local Open Scope itree_scope.

(** * Effects *)

(** A source of numbers that follow from a seed: in C++ a 64-bit Mersenne
    Twister, in the model ([Model/Random.v]) its number.  Only the model may
    build one or look inside: a program doing so does not extract. *)
Inductive generator : Set := model_generator (number : nat).

(** Operations on random numbers; each is described at the function
    performing it, below. *)
Inductive randomE : Type -> Type :=
| NewGenerator : int -> randomE generator
| RandomInt : generator -> randomE int
| SystemInt : randomE int
| SystemBytes : int -> randomE string.

(** * Sources *)

(** The generator of this seed: always the same numbers. *)
Definition new_generator {E} `{randomE -< E} (seed : int) : itree E generator := embed (NewGenerator seed).
(** The next number of [g]: any [int], each as likely. *)
Definition random_int {E} `{randomE -< E} (g : generator) : itree E int := embed (RandomInt g).
(** A number from the system: any [int], each as likely. *)
Definition system_int {E} `{randomE -< E} : itree E int := embed SystemInt.
(** [n] bytes from the system, or [PrimString.max_length] (16777211) if that is
    less. *)
Definition system_bytes {E} `{randomE -< E} (n : int) : itree E string := embed (SystemBytes n).
(** A generator with a seed from the system: other numbers each time. *)
Definition system_generator {E} `{randomE -< E} : itree E generator :=
  seed <- system_int ;; new_generator seed.

(** * Numbers in a range *)

(** The greatest [int] that may be reduced modulo [n]: up to it there are
    equally many for each remainder.  [n] is not 0. *)
Definition last_fair (n : int) : int :=
  PrimInt63.sub 9223372036854775807 (PrimInt63.mod (PrimInt63.add (PrimInt63.mod 9223372036854775807 n) 1) n).

(** What is made of the number [x] drawn for one below [n]: its remainder, or
    another try. *)
Definition reduce (n x : int) : unit + int :=
  if PrimInt63.leb x (last_fair n) then inr (PrimInt63.mod x n) else inl tt.

(** A number from 0 to [n - 1], each as likely; 0 if [n] is 0. *)
Definition random_below {E} `{randomE -< E} (g : generator) (n : int) : itree E int :=
  if PrimInt63.eqb n 0 then Ret 0%uint63
  else ITree.iter (fun _ : unit => x <- random_int g ;; Ret (reduce n x)) tt.
(** The same, from the system. *)
Definition system_below {E} `{randomE -< E} (n : int) : itree E int :=
  if PrimInt63.eqb n 0 then Ret 0%uint63
  else ITree.iter (fun _ : unit => x <- system_int ;; Ret (reduce n x)) tt.

(** A number from [low] to [high], both included, each as likely; [low] if
    [high] is less. *)
Definition random_between {E} `{randomE -< E} (g : generator) (low high : int) : itree E int :=
  if PrimInt63.leb high low then Ret low
  else
    let more := PrimInt63.add (PrimInt63.sub high low) 1 in
    if PrimInt63.eqb more 0 then random_int g
    else x <- random_below g more ;; Ret (PrimInt63.add low x).

(** * Other choices *)

(** [true] or [false], as likely. *)
Definition random_bool {E} `{randomE -< E} (g : generator) : itree E bool :=
  x <- random_int g ;; Ret (PrimInt63.ltb x 4611686018427387904).
(** [true] in [times] of [out_of] cases: always if [times] is [out_of] or
    more. *)
Definition random_chance {E} `{randomE -< E} (g : generator) (times out_of : int) : itree E bool :=
  if PrimInt63.leb out_of times then Ret true
  else x <- random_below g out_of ;; Ret (PrimInt63.ltb x times).
(** A number from 0 to 1, 1 not included: a multiple of 2^-53, each as
    likely. *)
Definition random_float {E} `{randomE -< E} (g : generator) : itree E float :=
  x <- random_int g ;; Ret (PrimFloat.mul (PrimFloat.of_uint63 (PrimInt63.lsr x 10)) 0x1p-53%float).

(** One of the elements of [a], each as likely; [None] if there are none. *)
Definition choose {E} `{randomE -< E} {A} (g : generator) (a : array A) : itree E (option A) :=
  if PrimInt63.eqb (PrimArray.length a) 0 then Ret None
  else i <- random_below g (PrimArray.length a) ;; Ret (Some (PrimArray.get a i)).

(** [a] with the elements at [i] and [j] exchanged. *)
Definition exchange {A} (a : array A) (i j : int) : array A :=
  let x := PrimArray.get a i in
  let y := PrimArray.get a j in
  PrimArray.set (PrimArray.set a i y) j x.

(** One step of [shuffle], with the elements from [n] on in place: one of the
    [n] before goes last among them. *)
Definition shuffle_step {E} `{randomE -< E} {A} (g : generator) (sofar : int * array A)
  : itree E (int * array A + array A) :=
  let (n, a) := sofar in
  if PrimInt63.leb n 1 then Ret (inr a)
  else
    i <- random_below g n ;;
    let n := PrimInt63.sub n 1 in
    Ret (inl (n, exchange a i n)).

(** The elements of [a] in another order, each order as likely as [g]'s
    numbers can make it. *)
Definition shuffle {E} `{randomE -< E} {A} (g : generator) (a : array A) : itree E (array A) :=
  ITree.iter (shuffle_step g) (PrimArray.length a, a).

(** * The C++

    The Mersenne Twister of [<random>], whose numbers the C++ standard fixes;
    its distributions are not used, which each library writes its own way. *)
Module RandomCpp.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Section Bodies.
Variable ns : string.

(** The name [x] of the library. *)
Definition lib (x : string) : string := cat ns (cat "::" x).

(** The type of a handle: a shared engine. *)
Definition generator_type : TypeExpr := Apply (lib "shared_ptr") [TypeArg (Name "std::mt19937_64")].

Definition new_generator_body (seed : Term) : Term :=
  Call (lib "make_shared") [Name "std::mt19937_64"] [wrap U64 seed].

(** An [int] has 63 bits: the upper ones of 64. *)
Definition upper_bits (x : Term) : Term := exact I64 (Binop Shr x (lit 1)).

Definition random_int_body (g : Term) : Term := upper_bits (Invoke (Unop Deref g) []).

(** The device gives 32 bits at a time. *)
Definition system_int_body : list Stmt :=
  let bits := wrap U64 (Invoke (Var "device") []) in
  [Declare "device" (Name "std::random_device") [];
   Bind "high" bits;
   Return (upper_bits (Binop BitOr (Binop Shl (Var "high") (lit 32)) bits))].

Definition system_bytes_body (n : Term) : list Stmt :=
  [Declare "device" (Name "std::random_device") [];
   Declare "bytes" (Name (lib "string"))
     [to_size (Call (lib "min") [Int I64] [n; IntLit I64 16777211]); Verbatim "'\0'"];
   Do (Call (lib "generate") []
     [Method (Var "bytes") "begin" []; Method (Var "bytes") "end" []; Call "std::ref" [] [Var "device"]]);
   Return (Var "bytes")].

End Bodies.
End RandomCpp.
