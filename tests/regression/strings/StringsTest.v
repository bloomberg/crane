(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The operations on strings ([Mapping.Std.Strings]): what Rocq computes of each on
    pseudo-random strings of a few bytes, so that they often have one another
    in them, is compared with what the extracted C++ answers; and programs with
    them are run and proved correct. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Mapping.Std.Strings.
From Crane Require Utils.Bytes Utils.StringsFacts.
Import ListNotations.
Local Open Scope pstring_scope.
Set Crane Loopify.

Module StringsTest.

(** "width = 80" *)
Definition setting (line : string) : option (string * int) :=
  match Str.split_first "=" line with
  | Some (name, value) =>
    match Str.to_int (Str.trim value) with
    | Some n => Some (Str.trim name, n)
    | None => None
    end
  | None => None
  end.

(** The words of a sentence, the last first. *)
Definition backwards (s : string) : string := Str.join " " (rev (Str.words s)).

Definition join_two (sep a b : string) : string := Str.join sep [a; b].

Definition count_parts (sep s : string) : nat := List.length (Str.split sep s).

(** * Against Rocq *)

Inductive answer : Set :=
| Is (b : bool)
| At (i : int)
| Maybe (i : option int)
| Text (s : string)
| Texts (l : list string)
| Pair (p : option (string * string)).

(** A number that is another, as a rule, for another answer. *)
Definition mix (h b : int) : int := PrimInt63.add (PrimInt63.mul h 1099511628211) (PrimInt63.add b 1).
Definition mix_text (h : int) (s : string) : int := mix (Str.fold mix s h) (PrimString.length s).
Fixpoint mix_texts (h : int) (l : list string) : int :=
  match l with [] => mix h 0 | s :: l => mix_texts (mix_text h s) l end.
Definition mix_answer (h : int) (a : answer) : int :=
  match a with
  | Is b => mix h (if b then 2 else 1)
  | At i => mix (mix h 3) i
  | Maybe (Some i) => mix (mix h 4) i
  | Maybe None => mix h 5
  | Text s => mix_text (mix h 6) s
  | Texts l => mix_texts (mix h 7) l
  | Pair (Some (s, t)) => mix_text (mix_text (mix h 8) s) t
  | Pair None => mix h 9
  end.
Fixpoint mix_answers (h : int) (l : list answer) : int :=
  match l with [] => h | a :: l => mix_answers (mix_answer h a) l end.

(** All of them, on three strings and two positions. *)
Definition answers (s t u : string) (i j : int) : list answer :=
  [Is (Str.eqb s t); Is (Str.eqb s s); Is (Str.starts_with t s); Is (Str.ends_with t s);
   At (Str.search t s i); At (Str.search_any t s i); At (Str.search_other t s i); At (Str.end_of_other t s);
   Text (Str.append s t); Text (Str.push s i); Text (Str.between s i j); Text (Str.from s i); Text (Str.of_int i);
   Is (Str.is_empty s); Maybe (Str.find t s); Is (Str.contains t s);
   Text (Str.trim_start s); Text (Str.trim_end s); Text (Str.trim s);
   Texts (Str.split t s); Pair (Str.split_first t s); Texts (Str.lines s); Texts (Str.words s);
   Text (Str.join t [s; u; s]); Text (Str.replace_all t u s); Text (Str.lower s); Text (Str.upper s);
   Maybe (Str.to_int s); Maybe (Str.to_int (Str.of_int i)); Text (Str.join t (Str.split t s))].

Definition random (seed : int) : int :=
  PrimInt63.lsr (PrimInt63.add (PrimInt63.mul seed 6364136223846793005) 1442695040888963407) 1.
Definition below (n seed : int) : int := PrimInt63.mod (PrimInt63.lsr seed 20) n.

(** Up to [n] of the bytes of [alphabet]. *)
Fixpoint some_bytes (alphabet : string) (n : nat) (seed : int) : string :=
  match n with
  | O => ""
  | S n =>
    if PrimInt63.eqb (below 8 seed) 0 then ""
    else PrimString.cat (PrimString.make 1 (PrimString.get alphabet (below (PrimString.length alphabet) (random seed))))
           (some_bytes alphabet n (random (random seed)))
  end.
Definition alphabets : list string :=
  Eval vm_compute in
    ["ab"; "a b"; of_list [32; 10; 97]%uint63; "aB zZ@[`{"; "0123456789"; "09"; of_list [0; 200; 255; 32]%uint63;
     of_list [9; 10; 11; 12; 13; 32; 97; 14; 8]%uint63].

(** Positions: some in the string, some past its end, and one that wraps. *)
Definition some_position (seed : int) : int :=
  if PrimInt63.eqb (below 9 seed) 0 then PrimInt63.sub 0 (below 3 (random seed)) else below 14 (random seed).

Fixpoint pick (l : list string) (i : int) : string :=
  match l with [] => "" | s :: l => if PrimInt63.eqb i 0 then s else pick l (PrimInt63.sub i 1) end.

(** The case numbered [n]: one number for its answers, of which there are
    thirty. *)
Definition case (n : int) : int :=
  let r0 := random (random n) in
  let r1 := random r0 in let r2 := random r1 in let r3 := random r2 in let r4 := random r3 in
  let alphabet := pick alphabets (PrimInt63.mod n 8) in
  mix_answers 0
    (answers (some_bytes alphabet 24 r0) (some_bytes alphabet 3 r1) (some_bytes alphabet 4 r2)
       (some_position r3) (some_position r4)).
Definition expected : list int := Eval vm_compute in map (fun n => case (of_Z (Z.of_nat n))) (seq 0 400).

(** The number of the first case from [n] on with another answer. *)
Fixpoint first_difference (n : int) (l : list int) : option int :=
  match l with
  | [] => None
  | h :: l => if PrimInt63.eqb (case n) h then first_difference (PrimInt63.add n 1) l else Some n
  end.
Definition differs (_ : unit) : option int := first_difference 0 expected.

End StringsTest.

(** * Proofs *)
Module Proofs.
Import StringsTest Str Utils.Bytes StringsFacts.

(** A setting that is read is one in the line, around its first equals
    sign. *)
Theorem setting_sound line name n :
  setting line = Some (name, n) ->
  exists left right, to_list line = (to_list left ++ to_list "=" ++ to_list right)%list /\
    contains "=" left = false /\ trim left = name /\ to_int (trim right) = Some n.
Proof.
  unfold setting. destruct (split_first "=" line) as [[left right] |] eqn:Hs; [| discriminate ].
  destruct (to_int (trim right)) as [m |] eqn:Hm; [| discriminate ]. intros [= <- <-].
  destruct (split_first_spec _ _ _ _ Hs) as [Hline Hfirst]. exists left, right. repeat split; auto.
  destruct (contains "=" left) eqn:Hin; [| reflexivity ]. apply contains_spec in Hin. destruct Hin as [k Hk].
  exfalso. apply (Hfirst k).
  - pose proof (occurs_length _ _ _ Hk) as Hfits. change (List.length (to_list "=")) with 1 in Hfits. lia.
  - destruct Hk as (l & r & Hleft & Hl). exists l, (r ++ to_list "=" ++ to_list right)%list.
    split; [| exact Hl ]. rewrite Hline, Hleft. now rewrite <- !app_assoc.
Qed.

(** What is written of a setting is read back. *)
Example setting_written : map (fun n => setting (PrimString.cat "size = " (of_int n))) [0; 80; 9223372036854775807]%uint63 =
  [Some ("size", 0%uint63); Some ("size", 80%uint63); Some ("size", 9223372036854775807%uint63)].
Proof. vm_compute. reflexivity. Qed.
End Proofs.

Crane Extraction "strings" StringsTest.
