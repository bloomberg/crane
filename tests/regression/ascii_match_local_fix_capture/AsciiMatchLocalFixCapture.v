(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A character matched to its bits inside a function passed to [forallb], one
    bit given to a local fixpoint for a parameter it never reads: the
    argument is dropped and the match then reads nothing, so the function's
    closure captures no character, whose parameter C++ leaves unnamed.
    Found by cranefuzz (FZ_FUN_POLY, FZ_MORE).  [t1 = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List Ascii.
Import ListNotations.

Module AsciiMatchLocalFixCapture.

Definition f (e : ascii) (m : list nat) : bool :=
  forallb (fun _ : nat =>
    match e with
    | Ascii b _ _ _ _ _ _ _ =>
      (fix go (l : list nat) (acc : bool) {struct l} : bool :=
         match l with
         | [] => true
         | _ :: r => go r b
         end) [0] true
    end) m.

Definition t1 : nat := if f (Ascii true false false false false false false false) [1] then 1 else 0.

End AsciiMatchLocalFixCapture.

Crane Extraction "ascii_match_local_fix_capture" AsciiMatchLocalFixCapture.
