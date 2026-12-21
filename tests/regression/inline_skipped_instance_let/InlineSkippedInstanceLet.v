(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Inlining a definition generic in its event family, at a family whose
    [E -< F] instance is a constant applied to type arguments (not an
    atom), and whose instance parameter it reads twice: the instance is
    bound by a [let] at a type with no spelling, which was printed
    [auto h = ;].  Such a let declares nothing now: [bump] is inlined into
    [increment], the instance erased; 5. *)

From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree.
From Crane Require Monad.STM.

Module InlineSkippedInstanceLet.

(** Every TVar holds a number. *)
Notation V := (fun _ : nat => nat).

Section Programs.
Context {R : STM.TVars}.

(** Read [x] and write back its successor: two uses of the instance. *)
Definition bump {E} `{STM.tvarE R V -< E} (x : STM.tvar nat) : itree E unit :=
  v <- STM.read_tvar x ;;
  STM.write_tvar x (S v).

(** [x + 1], through a TVar. *)
Definition increment (x : nat) : itree (STM.runStmE R V) nat :=
  c <- STM.atomically (STM.new_tvar x) ;;
  STM.atomically (bump c) ;;
  STM.atomically (STM.read_tvar c).

End Programs.
Crane Extraction Inline bump.

End InlineSkippedInstanceLet.

Crane Extraction "inline_skipped_instance_let" InlineSkippedInstanceLet.
