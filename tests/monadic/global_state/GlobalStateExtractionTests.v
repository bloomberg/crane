From Stdlib Require Import
  Arith.PeanoNat
  PrimString
.

From ITree Require Import Events.Exception ITree.

From Crane Require Monad.ST.
From Crane Require Import
  Extraction
  Mapping.Std.NatInt
  Monad.Error
  Mapping.Std.IO
  Monad.ITree
.

From CraneTestsMonadic.global_state Require Import GlobalStateExamples.

Import Monads.
Local Open Scope monad_scope.

Module GlobalStateTests.
  (** The store and failure at the C++ references. *)
  Notation E0 := (ST.stE ST.cpp_refs (fun _ : nat => nat) +' exceptE Err).

  (** [GlobalStateExamples.new_and_read_both_nat] at the C++ references. *)
  Definition new_and_read_both_nat := @new_and_read_both_nat ST.cpp_refs.
  (** [GlobalStateExamples.fib_Glob], unfolded so it extracts here. *)
  Definition fib_Glob := Eval unfold fib_Glob, fib_loop in (@fib_Glob ST.cpp_refs).
  (** [GlobalStateExamples.fib_fun], unfolded so it extracts here. *)
  Definition fib_fun := Eval unfold fib_fun in fib_fun.

  (** A new counter, which the C++ caller keeps across programs. *)
  Definition counter := start_counter (R := ST.cpp_refs) (E := E0).
  (** [GlobalStateExamples.counter_next] at the C++ references. *)
  Definition counter_next_mine := counter_next (R := ST.cpp_refs) (E := E0).

  (** A fresh name from [counter]. *)
  Definition gensym (counter : ST.ref nat) (prefix : string) : itree E0 string :=
    v <- counter_next_mine counter;;
    Ret (PrimString.cat prefix (string_of_nat v)).

  (** [GlobalStateExamples.gensyms_io]: the store runs in place
      ([ST.run_global_cpp]), the console stays an effect of the program. *)
  Definition gensyms_io (prefix : string) (n : nat)
    : itree (consoleE +' exceptE Err) (list string) :=
    ST.run_global_cpp (gensyms_io (R := ST.cpp_refs) prefix n).

End GlobalStateTests.

Set Crane Loopify.

Crane Extraction "global_state" GlobalStateTests.
