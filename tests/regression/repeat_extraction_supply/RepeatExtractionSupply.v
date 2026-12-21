(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** One Rocq process running every kind of Crane command that reconstructs
    types, one after another: a single declaration looked up, an extraction
    that fails part way, the extraction of a proof in progress, a
    successful extraction, a separate extraction of the same library, and a
    lookup again after them.  Each starts a
    reconstruction supply of its own, and freezing hands the one it ends
    with to the passes after it; a command must neither see what an
    earlier one left behind -- a failed one included -- nor disturb the
    supply of the program it is lowering.  The commands run while this file
    is compiled, so an anomaly fails the test; the test executable checks
    what the successful extraction computes. *)

From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module RepeatExtractionSupply.
  Definition pick {A : Type} (b : bool) (x y : A) : A := if b then x else y.

  Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

  Definition five : nat := twice S 3.

  Definition chosen : nat := pick false five (twice (pick true S S) 0).
End RepeatExtractionSupply.

(* A declaration's signature, before any extraction. *)
Crane Extraction RepeatExtractionSupply.pick.

Module TooBig.
  Definition big : nat := RepeatExtractionSupply.twice (fun n => n) 18446744073709551616.
End TooBig.

(* An extraction that fails after reconstructing its types. *)
Fail Crane Extraction "repeat_extraction_supply_too_big" TooBig.

(* The proof in progress, between two extractions. *)
Lemma shown : nat -> nat.
Proof.
  intro n. exact (RepeatExtractionSupply.pick true (RepeatExtractionSupply.twice S n) n).
  Crane Show Extraction.
Defined.

Crane Extraction "repeat_extraction_supply" RepeatExtractionSupply.

(* The same library extracted separately, into a file of its own. *)
Crane Separate Extraction RepeatExtractionSupply.chosen.

(* A lookup after the extractions, of a declaration they froze. *)
Crane Extraction RepeatExtractionSupply.chosen.
