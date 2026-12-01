(** Programs over a store of [nat]s, written for [ST.run_global]: two
    references, Fibonacci in a loop, a counter that outlives the program
    making it, and names from that counter printed as they are made (store
    and console together). *)

From Stdlib Require Import
  Arith.PeanoNat
  List
  PrimString
.

From ITree Require Import
  Events.Exception
  ITree
.

From Crane Require Monads.ST.
From Crane Require Import
  Mapping.NatInt
  Monads.Error
  Monads.IO
  Monads.ITree
.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

Section NatExampleTrees.

  (** The programs are polymorphic in [R], as [ST.run_global] requires. *)
  Context {R : ST.Refs}.

  (** Nats only for this example. *)
  Notation V := (fun _ : nat => nat).
  (** The store and failure. *)
  Notation E0 := (ST.Event R V +' exceptE Err).
  (** The store, the console and failure. *)
  Notation E1 := (ST.Event R V +' consoleE +' exceptE Err).

  (** Two references, read back. *)
  Definition new_and_read_both_nat : itree E0 (nat * nat) :=
    r1 <- ST.new_ref 5;;
    r2 <- ST.new_ref 6;;
    x1 <- ST.read_ref r1;;
    x2 <- ST.read_ref r2;;
    Ret (x1, x2).

  (** A reference read back. *)
  Definition tree_simp_nat : itree E0 nat :=
    v <- ST.new_ref 5;;
    ST.read_ref v.

  (** A reference is abstract: it cannot be stored as the number it is in
      the model, so no location escapes. *)
  Fail Definition tree_escape_nat : itree E0 nat :=
    v <- ST.new_ref 5;;
    ST.write_ref v v;;
    ST.read_ref v.

  (** Nor can it be taken apart. *)
  Fail Definition tree_escape_match (v : ST.ref nat) : nat :=
    match v with O => 0 | S n => n end.

  (** A reference overwritten, read back. *)
  Definition tree_simp_another_nat : itree E0 nat :=
    v <- ST.new_ref 5;;
    ST.write_ref v 6;;
    val <- ST.read_ref v;;
    Ret val.

  (** Add one to [v]. *)
  Definition write_incr_one (v : ST.ref nat) : itree E0 unit :=
    a <- ST.read_ref v;;
    ST.write_ref v (a + 1).

  (** "swap" from "Lazy Functional State Threads", by John Launchbury and
      Simon L Peyton Jones: one store type, so no code to spell. *)
  Definition swap (v w : ST.ref nat) : itree E0 unit :=
    a <- ST.read_ref v;;
    b <- ST.read_ref w;;
    ST.write_ref v b;;
    ST.write_ref w a.

  (** Run [k] steps of [(x, y) := (y, x + y)] and return [x] (after
      https://wiki.haskell.org/Monad/ST). *)
  Fixpoint fib_loop (k : nat) (x y : ST.ref nat) : itree E0 nat :=
    match k with
    | 0 => ST.read_ref x
    | Datatypes.S k' =>
        x' <- ST.read_ref x;;
        y' <- ST.read_ref y;;
        ST.write_ref x y';;
        ST.write_ref y (x' + y');;
        fib_loop k' x y
    end.

  (** The [n]th Fibonacci number, computed in two references. *)
  Definition fib_Glob (n : nat) : itree E0 nat :=
    if Nat.ltb n 2
    then Ret n
    else
      x <- ST.new_ref 0;;
      y <- ST.new_ref 1;;
      fib_loop n x y.

  (** A counter from [0]: a reference the caller keeps. *)
  Definition start_counter {E : Type -> Type} `{ST.Event R V -< E}
    : itree E (ST.ref nat) :=
    ST.new_ref 0.

  (** The counter's value, then one more in it. *)
  Definition counter_next {E : Type -> Type} `{ST.Event R V -< E} (ctr : ST.ref nat)
    : itree E nat :=
    a <- ST.read_ref ctr;;
    ST.write_ref ctr (a + 1);;
    Ret a.

  (** A fresh name, [prefix] then the counter's value, printed as made. *)
  Definition gensym_io (ctr : ST.ref nat) (prefix : string) : itree E1 string :=
    v <- counter_next ctr;;
    let s := PrimString.cat prefix (string_of_nat v) in
    print_endline s;;
    Ret s.

  (** [n] fresh names from a new counter, in order. *)
  Definition gensyms_io (prefix : string) (n : nat) : itree E1 (list string) :=
    ctr <- start_counter;;
    names <- ST.for_each_with (seq 0 n) [] (fun acc _ =>
      s <- gensym_io ctr prefix;;
      Ret (s :: acc));;
    Ret (rev names).

End NatExampleTrees.

(** The [n]th Fibonacci number by the doubly recursive definition. *)
Definition fib_fun (n : nat) : nat :=
  let fix fib' (n : nat) :=
    match n with
    | 0 => 0
    | 1 => 1
    | Datatypes.S (Datatypes.S m as m0) => fib' m0 + fib' m
    end in
  fib' n.
