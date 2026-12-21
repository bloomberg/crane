(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Working with strings (flavor-independent): comparing, searching, splitting,
   joining, trimming, and numbers to and from text.

<<
   (* "width = 80" *)
   Definition setting (line : string) : option (string * int) :=
     match Str.split_first "=" line with
     | Some (name, value) =>
       match Str.to_int (Str.trim value) with
       | Some n => Some (Str.trim name, n)
       | None => None
       end
     | None => None
     end.
>>

   All are in the module [Str], and are written with its name.  A string is
   [PrimString]'s: bytes, a character being an [int] from 0 to 255 and a
   position one that counts from 0.  So the operations know nothing of
   encodings: they are right on UTF-8, where no character is part of
   another, but the change of case is of the ASCII letters alone.

   A few operations are single calls of [std::string]'s in C++; here they are
   defined by the lists of their bytes, which says what they do.  The others
   are programs written with those.  [StringsFacts.v] has what is proved of
   them.

   A result longer than [PrimString.max_length] bytes is cut there, as that of
   [PrimString.cat] is.

   Flavor files ([Mapping/Std/Strings.v], [Mapping/BDE/Strings.v]) re-export this module and add the
   extraction mappings.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia ZifyUint63 Wf_nat Wellfounded.
From Crane Require Extraction.
From Crane Require Import Mapping.Descriptor Mapping.Cpp Utils.Bytes.
Import ListNotations.
Local Abbreviation length := List.length.

(** * On lists of bytes *)

Fixpoint is_prefix (t c : bytes) : bool :=
  match t, c with
  | [], _ => true
  | a :: t, b :: c => PrimInt63.eqb a b && is_prefix t c
  | _, _ => false
  end%bool.

(** How many bytes of [c] are before the first place where [p] holds of the
    rest: all, if it does nowhere. *)
Fixpoint first_where (p : bytes -> bool) (c : bytes) : nat :=
  match c with
  | [] => 0
  | _ :: c' => if p c then 0 else S (first_where p c')
  end.
(** How many bytes of [c] are left once the last ones are dropped, while [p]
    holds of them. *)
Fixpoint kept_where (p : int -> bool) (c : bytes) : nat :=
  match c with
  | [] => 0
  | b :: c => match kept_where p c with O => if p b then 0 else 1 | S n => S (S n) end
  end.
Definition is_in (set : bytes) (b : int) : bool := existsb (PrimInt63.eqb b) set.
(** Whether [p] holds of the first byte. *)
Definition starts (p : int -> bool) (c : bytes) : bool := match c with b :: _ => p b | [] => false end.

(** The first position of [s] from [i] on where [p] holds of the rest, or the
    length of [s]. *)
Definition position_where (p : bytes -> bool) (s : string) (i : int) : int :=
  if PrimInt63.leb i (PrimString.length s)
  then PrimInt63.add i (int_of (first_where p (skipn (nat_of i) (to_list s))))
  else PrimString.length s.

(** The digits of [n], the last [fuel] of them. *)
Fixpoint decimal (fuel : nat) (n : int) : bytes :=
  match fuel with
  | O => []
  | S fuel =>
    (if PrimInt63.ltb n 10 then [] else decimal fuel (PrimInt63.div n 10)) ++ [PrimInt63.add 48 (PrimInt63.mod n 10)]
  end.

(** * What a loop over a string needs

    Each goes on from a later position, while there is one: by this order it
    ends. *)
Section Loops.
Variable s : string.

Definition ahead (j i : int) : Prop := nat_of i < nat_of j /\ nat_of i < nat_of (PrimString.length s).
Lemma ahead_wf : well_founded ahead.
Proof.
  apply (well_founded_lt_compat _ (fun i => nat_of (PrimString.length s) - nat_of i)). unfold ahead. lia.
Qed.
(** Enough of the proof to compute with. *)
Definition loop (i : int) : Acc ahead i := Acc_intro_generator 32 ahead_wf i.

Lemma ahead_one i : PrimInt63.ltb i (PrimString.length s) = true -> ahead (PrimInt63.add i 1) i.
Proof.
  intros Hi. apply Uint63.ltb_spec in Hi. unfold ahead, nat_of.
  pose proof (Uint63.to_Z_bounded (PrimString.length s)). pose proof (Uint63.to_Z_bounded i).
  rewrite Uint63.add_spec. change (Uint63.to_Z 1) with 1%Z. rewrite Z.mod_small by lia. lia.
Qed.

Lemma first_where_le p c : first_where p c <= length c.
Proof. induction c as [| b c IH]; cbn; [ lia |]. destruct (p _); lia. Qed.

Lemma position_where_spec p i :
  nat_of i <= length (to_list s) ->
  nat_of (position_where p s i) = nat_of i + first_where p (skipn (nat_of i) (to_list s)).
Proof.
  intros Hi. unfold position_where. rewrite leb_nat, nat_of_length. rewrite (proj2 (Nat.leb_le _ _) Hi).
  pose proof (first_where_le p (skipn (nat_of i) (to_list s))) as Hk. rewrite length_skipn in Hk.
  pose proof (length_to_list s) as Hs. pose proof (Uint63.to_Z_bounded (PrimString.length s)) as Hb.
  assert (Hn : nat_of (int_of (first_where p (skipn (nat_of i) (to_list s)))) = first_where p (skipn (nat_of i) (to_list s))).
  { apply nat_of_int_of. unfold char63 in *. lia. }
  rewrite nat_of_add; [ now rewrite Hn |]. rewrite !to_Z_nat_of, Hn. unfold char63 in *. lia.
Qed.
Lemma position_where_past p i : length (to_list s) < nat_of i -> position_where p s i = PrimString.length s.
Proof.
  intros Hi. unfold position_where. rewrite leb_nat, nat_of_length.
  now rewrite (proj2 (Nat.leb_gt _ _) Hi).
Qed.

(** A position found is not before where the search started. *)
Lemma position_where_found p i j :
  j = position_where p s i -> PrimInt63.ltb j (PrimString.length s) = true ->
  nat_of i <= nat_of j < length (to_list s).
Proof.
  intros -> Hj. assert (Hlt : nat_of (position_where p s i) < length (to_list s)).
  { rewrite <- nat_of_length. apply Uint63.ltb_spec in Hj.
    pose proof (Uint63.to_Z_bounded (position_where p s i)). unfold nat_of. lia. }
  destruct (Nat.le_gt_cases (nat_of i) (length (to_list s))) as [Hi | Hi].
  - rewrite position_where_spec in * by exact Hi. lia.
  - rewrite position_where_past in Hlt by exact Hi. rewrite nat_of_length in Hlt. lia.
Qed.
Lemma position_where_le p i : nat_of (position_where p s i) <= length (to_list s).
Proof.
  destruct (Nat.le_gt_cases (nat_of i) (length (to_list s))) as [Hi | Hi].
  - rewrite position_where_spec by exact Hi. pose proof (first_where_le p (skipn (nat_of i) (to_list s))) as Hk.
    rewrite length_skipn in Hk. unfold char63 in *. lia.
  - rewrite position_where_past by exact Hi. rewrite nat_of_length. lia.
Qed.
End Loops.

Module Str.

(** * Single calls

    What each is in C++ is in [StringCpp], below. *)

(** Whether [a] and [b] have the same bytes. *)
Definition eqb (a b : string) : bool := match PrimString.compare a b with Eq => true | _ => false end.
(** Whether the first bytes of [s] are [t]. *)
Definition starts_with (t s : string) : bool := is_prefix (to_list t) (to_list s).
(** Whether the last bytes of [s] are [t]. *)
Definition ends_with (t s : string) : bool := is_prefix (rev (to_list t)) (rev (to_list s)).
(** The first position from [i] on where [t] is in [s], or the length of [s]
    if there is none.  [find] tells the two apart where [t] can be empty. *)
Definition search (t s : string) (i : int) : int := position_where (is_prefix (to_list t)) s i.
(** The first position from [i] on of a byte of [s] that is one of [set], or
    the length of [s]. *)
Definition search_any (set s : string) (i : int) : int := position_where (starts (is_in (to_list set))) s i.
(** The first position from [i] on of a byte of [s] that is none of [set], or
    the length of [s]. *)
Definition search_other (set s : string) (i : int) : int :=
  position_where (starts (fun b => negb (is_in (to_list set) b))) s i.
(** The position after the last byte of [s] that is none of [set]; 0 if all
    are. *)
Definition end_of_other (set s : string) : int := int_of (kept_where (is_in (to_list set)) (to_list s)).
(** [PrimString.cat], adding to [s] in place where that is not used again: for
    loops that build a string. *)
Definition append (s t : string) : string := PrimString.cat s t.
(** [s] and the byte [b], in the same way. *)
Definition push (s : string) (b : int) : string := PrimString.cat s (PrimString.make 1 b).
(** The bytes of [s] from the position [i] to the position [j], which is not
    before it. *)
Definition between (s : string) (i j : int) : string := PrimString.sub s i (PrimInt63.sub j i).
(** The bytes of [s] from the position [i] on. *)
Definition from (s : string) (i : int) : string := PrimString.sub s i (PrimInt63.sub (PrimString.length s) i).
(** [n] in decimal. *)
Definition of_int (n : int) : string := of_list (decimal 19 n).

(** * Searching *)

(** Whether [s] has no bytes. *)
Definition is_empty (s : string) : bool := PrimInt63.eqb (PrimString.length s) 0.
(** The first position where [t] is in [s]. *)
Definition find (t s : string) : option int :=
  let i := search t s 0 in
  if PrimInt63.leb (PrimInt63.add i (PrimString.length t)) (PrimString.length s) then Some i else None.
(** Whether [t] is in [s]. *)
Definition contains (t s : string) : bool := match find t s with Some _ => true | None => false end.

(** * Trimming *)

(** Space, and the control characters that move the cursor: tab, newline,
    vertical tab, form feed and carriage return. *)
Definition spaces : string := Eval vm_compute in of_list [32; 9; 10; 11; 12; 13]%uint63.

(** [s] without the [spaces] it starts with. *)
Definition trim_start (s : string) : string := from s (search_other spaces s 0).
(** [s] without the [spaces] it ends with. *)
Definition trim_end (s : string) : string := between s 0 (end_of_other spaces s).
(** [s] without the [spaces] at either end. *)
Definition trim (s : string) : string := between s (search_other spaces s 0) (end_of_other spaces s).

(** * Splitting *)

Lemma separator_ahead sep s i j :
  is_empty sep = false -> j = search sep s i -> PrimInt63.ltb j (PrimString.length s) = true ->
  ahead s (PrimInt63.add j (PrimString.length sep)) i.
Proof.
  intros Hsep Hj Hlt. pose proof (position_where_found s _ i j Hj Hlt) as [Hij Hjs].
  unfold is_empty in Hsep. apply Uint63.eqb_false_spec in Hsep.
  assert (Hne : nat_of (PrimString.length sep) <> 0).
  { intros H0. apply Hsep. rewrite <- (int_of_nat_of (PrimString.length sep)), H0. reflexivity. }
  assert (Hmax : forall s, (Uint63.to_Z (PrimString.length s) <= 16777211)%Z).
  { intros s'. pose proof (valid_length s') as Hv. exact Hv. }
  pose proof (Hmax sep). pose proof (Hmax s). pose proof (nat_of_length s) as Hs.
  unfold ahead. rewrite nat_of_add; [ lia |].
  rewrite (to_Z_nat_of j). change Uint63.wB with 9223372036854775808%Z. rewrite (to_Z_nat_of (PrimString.length s)) in *. lia.
Qed.

(** The parts of [s] from [i] on, between occurrences of [sep]. *)
Fixpoint split_from (sep s : string) (Hsep : is_empty sep = false) (i : int) (H : Acc (ahead s) i) {struct H} : list string :=
  let j := search sep s i in
  match PrimInt63.ltb j (PrimString.length s) as more return PrimInt63.ltb j (PrimString.length s) = more -> list string with
  | true => fun Hmore =>
    between s i j
    :: split_from sep s Hsep (PrimInt63.add j (PrimString.length sep))
         (Acc_inv H (separator_ahead sep s i j Hsep eq_refl Hmore))
  | false => fun _ => [from s i]
  end eq_refl.
(** The parts of [s] between the occurrences of [sep], the empty ones too: one
    more than there are of those.  All of [s], if [sep] is empty. *)
Definition split (sep s : string) : list string :=
  match is_empty sep as e return is_empty sep = e -> list string with
  | true => fun _ => [s]
  | false => fun Hsep => split_from sep s Hsep 0 (loop s 0)
  end eq_refl.
(** What is before the first [sep] in [s] and what is after it. *)
Definition split_first (sep s : string) : option (string * string) :=
  match find sep s with
  | Some i => Some (between s 0 i, from s (PrimInt63.add i (PrimString.length sep)))
  | None => None
  end.
(** The lines of [s], without their newlines.  What is after the last newline
    is one, unless it is empty. *)
Definition lines (s : string) : list string :=
  if is_empty s then []
  else
    let n := PrimInt63.sub (PrimString.length s) 1 in
    split "
"%pstring (if PrimInt63.eqb (PrimString.get s n) 10 then between s 0 n else s).

Lemma word_ahead s i a b :
  a = search_other spaces s i -> PrimInt63.ltb a (PrimString.length s) = true -> b = search_any spaces s a ->
  ahead s b i.
Proof.
  intros Ha Hlt ->. pose proof (position_where_found s _ i a Ha Hlt) as [Hia Has]. unfold ahead. rewrite nat_of_length.
  split; [| lia ]. unfold search_any. rewrite position_where_spec by lia.
  destruct (Nat.eq_dec (nat_of i) (nat_of a)) as [Heq |]; [| lia ].
  (* the byte at [a] is no space *)
  assert (Hi : nat_of i <= length (to_list s)) by lia.
  pose proof (position_where_spec s (starts (fun b => negb (is_in (to_list spaces) b))) i Hi) as Hk.
  unfold search_other in Ha. rewrite <- Ha in Hk. rewrite Heq in *.
  assert (Hz : first_where (starts (fun b => negb (is_in (to_list spaces) b))) (skipn (nat_of a) (to_list s)) = 0) by lia.
  destruct (skipn (nat_of a) (to_list s)) as [| c l] eqn:Hskip.
  { apply (f_equal (@length _)) in Hskip. rewrite length_skipn in Hskip. cbn in Hskip. unfold char63 in *. lia. }
  cbn [first_where starts] in *. destruct (is_in (to_list spaces) c); [ discriminate Hz | lia ].
Qed.

(** The words of [s] from [i] on. *)
Fixpoint words_from (s : string) (i : int) (H : Acc (ahead s) i) {struct H} : list string :=
  let a := search_other spaces s i in
  match PrimInt63.ltb a (PrimString.length s) as more return PrimInt63.ltb a (PrimString.length s) = more -> list string with
  | true => fun Hmore =>
    let b := search_any spaces s a in
    between s a b :: words_from s b (Acc_inv H (word_ahead s i a b eq_refl Hmore eq_refl))
  | false => fun _ => []
  end eq_refl.
(** The longest parts of [s] with none of [spaces] in them: none is empty. *)
Definition words (s : string) : list string := words_from s 0 (loop s 0).

(** * Joining *)

(** [s], and [sep] and then the string for each of [l]. *)
Fixpoint join_onto (s sep : string) (l : list string) : string :=
  match l with
  | [] => s
  | t :: l => join_onto (append (append s sep) t) sep l
  end.
(** The strings [l] one after another, with [sep] between them. *)
Definition join (sep : string) (l : list string) : string :=
  match l with
  | [] => ""%pstring
  | s :: l => join_onto s sep l
  end.
(** [s] with [new] in the place of each [old], from the first; as it is, if
    [old] is empty. *)
Definition replace_all (old new s : string) : string := join new (split old s).

(** * Byte by byte *)

(** [f] of [a] and each byte of [s] from [i] on in turn. *)
Fixpoint fold_from {A : Type} (f : A -> int -> A) (s : string) (a : A) (i : int) (H : Acc (ahead s) i) {struct H} : A :=
  match PrimInt63.ltb i (PrimString.length s) as more return PrimInt63.ltb i (PrimString.length s) = more -> A with
  | true => fun Hmore =>
    fold_from f s (f a (PrimString.get s i)) (PrimInt63.add i 1) (Acc_inv H (ahead_one s i Hmore))
  | false => fun _ => a
  end eq_refl.
(** [f] of [a] and each byte of [s] in turn: [List.fold_left] of its bytes. *)
Definition fold {A : Type} (f : A -> int -> A) (s : string) (a : A) : A := fold_from f s a 0 (loop s 0).

(** The byte [b], in lower case if it is an ASCII letter. *)
Definition lower_byte (b : int) : int :=
  if (PrimInt63.leb 65 b && PrimInt63.leb b 90)%bool then PrimInt63.add b 32 else b.
(** The byte [b], in upper case if it is an ASCII letter. *)
Definition upper_byte (b : int) : int :=
  if (PrimInt63.leb 97 b && PrimInt63.leb b 122)%bool then PrimInt63.sub b 32 else b.
(** [s] with its ASCII letters in lower case. *)
Definition lower (s : string) : string := fold (fun t b => push t (lower_byte b)) s ""%pstring.
(** [s] with its ASCII letters in upper case. *)
Definition upper (s : string) : string := fold (fun t b => push t (upper_byte b)) s ""%pstring.

(** * Numbers *)

(** The number whose digits are those of [n] and then the byte [b], if that is
    a digit and it is less than 2^63. *)
Definition add_digit (n : option int) (b : int) : option int :=
  match n with
  | Some n =>
    if (PrimInt63.leb 48 b && PrimInt63.leb b 57)%bool then
      let d := PrimInt63.sub b 48 in
      if (PrimInt63.ltb n 922337203685477580 || (PrimInt63.eqb n 922337203685477580 && PrimInt63.leb d 7))%bool
      then Some (PrimInt63.add (PrimInt63.mul n 10) d) else None
    else None
  | None => None
  end.
(** The number that [s] is in decimal.  [None] if it has anything but digits,
    a sign or a space included ([trim]), or none, or is 2^63 or more. *)
Definition to_int (s : string) : option int :=
  if is_empty s then None else fold add_digit s (Some 0%uint63).

End Str.

(** * The C++

    [ns] being the namespace of the library, [std] or [bsl].  A search that
    finds nothing answers [npos], the greatest [size_t], so the least of that
    and the length is the length; and one more is 0. *)
Module StringCpp.
Import Crane.Cpp.
Local Open Scope pstring_scope.

(** The position that [method] finds [what] at. *)
Definition searched (ns method what : string) : Term :=
  exact I64
    (Call (cat ns "::min") [] [Method (Arg "s") method [Arg what; to_size (Arg "i")]; Method (Arg "s") "size" []]).
(** The bytes of [s] from its position [i], or its end if that is before; and
    as many as [count] of them. *)
Definition part (ns : string) (count : list Term) : Term :=
  Build (Name (cat ns "::string"))
    [Method (Arg "s") "substr" (Call (cat ns "::min") [] [to_size (Arg "i"); Method (Arg "s") "size" []] :: count)%list].

(** An own string longer by [t], cut as [PrimString.cat]'s is. *)
Definition lengthened (t : Term) : Term :=
  Method (Binop (Add Unchecked) (Arg "s") t) "substr" [lit 0; lit 16777211].

Definition equal : Term := Binop Equal (Arg "a") (Arg "b").
Definition holds (method : string) : Term := Method (Arg "s") method [Arg "t"].
Definition end_of_other_cpp : Term :=
  exact I64 (Binop (Add Unchecked) (Method (Arg "s") "find_last_not_of" [Arg "set"]) (lit 1)).

(** [s] is taken, to be added to in place, and the other read. *)
Definition growing {d : Declaration} (headers : list string) (other : string) (use : InputUse) (t : Term) : OperationMapping d :=
  {| operation_headers := headers;
     operation_cpp := Structured (lengthened t);
     operation_contract :=
       PureOperation
         [{| argument_name := "s"; argument_use := Take |}; {| argument_name := other; argument_use := use |}]
         ReturnValue [] |}.
End StringCpp.
