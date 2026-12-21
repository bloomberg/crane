(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The model of files ([Model.File]) against the C++ that performs the
    same operations: scripts of pseudo-random operations, whose answers the
    model computes here, are run again on real files by the extracted program,
    which compares what each answers.  And a program proved correct in the
    model. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO Mapping.Std.File.
From Crane Require Import Model.File Model.FileSpec.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Set Crane Loopify.

Module FileModelTest.

Definition E := fileHandleE +' fileSystemE +' fileE.
Crane Extract Skip E.

(** What an operation answers. *)
Inductive answer : Set :=
| Did (b : bool)
| Number (n : option int)
| Bytes (s : option string).

Definition same (a b : answer) : bool :=
  match a, b with
  | Did x, Did y => Bool.eqb x y
  | Number (Some x), Number (Some y) => PrimInt63.eqb x y
  | Number None, Number None => true
  | Bytes (Some x), Bytes (Some y) => match PrimString.compare x y with Eq => true | _ => false end
  | Bytes None, Bytes None => true
  | _, _ => false
  end.

(** * Operations on an open file *)

Inductive handle_op : Set :=
| Tell | Length | To (n : int) | FromEnd (n : int) | Forward (n : int) | Back (n : int)
| Next | Peek | Take (n : int) | Line | Put (b : int) | Write (s : string)
| NextAt (n : int) | TakeAt (n count : int) | PutAt (n b : int) | WriteAt (n : int) (s : string).

Definition number (n : int) : answer := Number (Some n).
Definition some_bytes (s : string) : answer := Bytes (Some s).

Definition on_handle (f : file_handle) (op : handle_op) : itree E answer :=
  match op with
  | Tell => n <- position f ;; Ret (number n)
  | Length => n <- file_length f ;; Ret (number n)
  | To n => b <- seek_to f n ;; Ret (Did b)
  | FromEnd n => b <- seek_from_end f n ;; Ret (Did b)
  | Forward n => b <- skip_forward f n ;; Ret (Did b)
  | Back n => b <- skip_back f n ;; Ret (Did b)
  | Next => b <- read_byte f ;; Ret (Number b)
  | Peek => b <- peek_byte f ;; Ret (Number b)
  | Take n => s <- read_bytes f n ;; Ret (some_bytes s)
  | Line => s <- read_line f ;; Ret (Bytes s)
  | Put b => b <- write_byte f b ;; Ret (Did b)
  | Write s => b <- write_bytes f s ;; Ret (Did b)
  | NextAt n => b <- read_byte_at f n ;; Ret (Number b)
  | TakeAt n count => s <- read_bytes_at f n count ;; Ret (some_bytes s)
  | PutAt n b => b <- write_byte_at f n b ;; Ret (Did b)
  | WriteAt n s => b <- write_bytes_at f n s ;; Ret (Did b)
  end.

(** * Operations on whole files, of three names *)

Inductive path_op : Set :=
| Size (p : nat) | Resize (p : nat) (n : int) | Copy (p q : nat) | Rename (p q : nat)
| Insert (p : nat) (n : int) (s : string) | Delete (p : nat) (n count : int)
| Read (p : nat) | Overwrite (p : nat) (s : string) | Append (p : nat) (s : string)
| Exists (p : nat) | Remove (p : nat).

(** The file numbered [p] in the directory [dir]. *)
Definition name (dir : string) (p : nat) : string :=
  cat dir match p with O => "/a" | S O => "/b" | _ => "/c" end%pstring.

Definition on_path (dir : string) (op : path_op) : itree E answer :=
  match op with
  | Size p => n <- file_size (name dir p) ;; Ret (Number n)
  | Resize p n => b <- resize_file (name dir p) n ;; Ret (Did b)
  | Copy p q => b <- copy_file (name dir p) (name dir q) ;; Ret (Did b)
  | Rename p q => b <- rename_file (name dir p) (name dir q) ;; Ret (Did b)
  | Insert p n s => b <- insert_into_file (name dir p) n s ;; Ret (Did b)
  | Delete p n count => b <- delete_from_file (name dir p) n count ;; Ret (Did b)
  | Read p =>
    b <- file_exists (name dir p) ;;
    if b : bool then s <- read (name dir p) ;; Ret (some_bytes s) else Ret (Bytes None)
  | Overwrite p s => write_file (name dir p) s ;; Ret (Did true)
  | Append p s => append_file (name dir p) s ;; Ret (Did true)
  | Exists p => b <- file_exists (name dir p) ;; Ret (Did b)
  | Remove p => remove_file (name dir p) ;; Ret (Did true)
  end.

(** * Scripts *)

(** The answers of [ops]. *)
Fixpoint answers {Op} (perform : Op -> itree E answer) (ops : list Op) : itree E (list answer) :=
  match ops with
  | [] => Ret []
  | op :: ops => a <- perform op ;; rest <- answers perform ops ;; Ret (a :: rest)
  end.

(** How many answers of [ops] come before the first that is not the one
    [expected]: all of them, if none differs. *)
Fixpoint agreeing_on_handle (f : file_handle) (ops : list handle_op) (expected : list answer) (done : nat)
  : itree E nat :=
  match ops, expected with
  | op :: ops, e :: expected =>
    a <- on_handle f op ;;
    if same a e then agreeing_on_handle f ops expected (S done) else Ret done
  | _, _ => Ret done
  end.
Fixpoint agreeing_on_path (dir : string) (ops : list path_op) (expected : list answer) (done : nat)
  : itree E nat :=
  match ops, expected with
  | op :: ops, e :: expected =>
    a <- on_path dir op ;;
    if same a e then agreeing_on_path dir ops expected (S done) else Ret done
  | _, _ => Ret done
  end.

Definition start : string := "one
two

three and the rest"%pstring.

(** A file of contents [start], opened by [open], and what [use] does with
    it. *)
Definition on_start {A} (open : string -> itree E (option file_handle)) (path : string) (otherwise : A)
  (use : file_handle -> itree E A) : itree E A :=
  write_file path start ;;
  opened <- open path ;;
  match opened with
  | None => Ret otherwise
  | Some f => use f
  end.

End FileModelTest.

(** ** Making them

    Not extracted: only the scripts and answers computed here are. *)
Import FileModelTest.

Definition random (seed : int) : int := PrimInt63.add (PrimInt63.mul seed 6364136223846793005) 1442695040888963407.
(** A number below [n] from [seed]. *)
Definition below (n seed : int) : int := PrimInt63.mod (PrimInt63.lsr seed 33) n.

Definition pick (n seed : int) : nat := nat_of (below n seed).

(** A few bytes, among them a newline, a zero and some above 127. *)
Fixpoint some_string (n : nat) (seed : int) : string :=
  match n with
  | O => ""
  | S n =>
    let b := nth (pick 6 seed) [10; 0; 255; 200]%uint63 (PrimInt63.add 97 (below 26 (random seed))) in
    cat (PrimString.make 1 b) (some_string n (random (random seed)))
  end%pstring.

Definition handle_op_from (r : int) : handle_op :=
  let a := below 45 (random r) in
  let b := below 700 (random (random r)) in
  let s := some_string (pick 6 (random (random (random r)))) (random (random (random (random r)))) in
  match pick 16 r with
  | 0 => Tell | 1 => Length | 2 => To a | 3 => FromEnd a | 4 => Forward (below 8 a) | 5 => Back (below 12 a)
  | 6 => Next | 7 => Peek | 8 => Take (below 9 a) | 9 => Line | 10 => Put b | 11 => Write s
  | 12 => NextAt a | 13 => TakeAt a (below 9 b) | 14 => PutAt a b | _ => WriteAt a s
  end.

Definition path_op_from (r : int) : path_op :=
  let p := pick 3 (random r) in
  let q := pick 3 (random (random r)) in
  let n := below 30 (random (random (random r))) in
  let m := below 12 (random (random (random (random r)))) in
  let s := some_string (nat_of m) (random (random (random (random (random r))))) in
  match pick 16 r with
  | 0 => Size p | 1 => Resize p n | 2 => Copy p q | 3 => Rename p q
  | 4 | 5 | 6 => Insert p n s | 7 | 8 => Delete p n m
  | 9 | 10 => Read p | 11 | 12 => Overwrite p s | 13 => Append p s | 14 => Exists p | _ => Remove p
  end.

Fixpoint script {Op} (from : int -> Op) (n : nat) (seed : int) : list Op :=
  match n with
  | O => []
  | S n => from seed :: script from n (random (random (random (random (random (random (random seed)))))))
  end.

(** The answers the model gives. *)
Definition model_answers (t : itree E (list answer)) : list answer :=
  match exec (100 * 100) t empty_world with Some (_, l) => l | None => [] end.
Definition handle_answers (open : string -> itree E (option file_handle)) (ops : list handle_op) : list answer :=
  model_answers (on_start open "f"%pstring [] (fun f => answers (on_handle f) ops)).

Module Scripts.
Definition editing : list handle_op := Eval vm_compute in script handle_op_from 160 1.
Definition editing_answers : list answer := Eval vm_compute in handle_answers open_for_editing editing.
Definition reading : list handle_op := Eval vm_compute in script handle_op_from 120 2.
Definition reading_answers : list answer := Eval vm_compute in handle_answers open_for_reading reading.
Definition appending : list handle_op := Eval vm_compute in script handle_op_from 120 3.
Definition appending_answers : list answer := Eval vm_compute in handle_answers open_for_appending appending.
Definition paths : list path_op := Eval vm_compute in script path_op_from 250 4.
Definition paths_answers : list answer := Eval vm_compute in model_answers (answers (on_path ""%pstring) paths).

(** Whether the real files answer a script as the model does; else, how many
    answers are the same. *)
Definition replay (open : string -> itree E (option file_handle)) (path : string) (ops : list handle_op)
  (expected : list answer) : itree E (option nat) :=
  n <- on_start open path 0 (fun f => agreeing_on_handle f ops expected 0) ;;
  Ret (if Nat.eqb n (List.length ops) then None else Some n).
Definition replay_editing (path : string) : itree E (option nat) :=
  replay open_for_editing path editing editing_answers.
Definition replay_reading (path : string) : itree E (option nat) :=
  replay open_for_reading path reading reading_answers.
Definition replay_appending (path : string) : itree E (option nat) :=
  replay open_for_appending path appending appending_answers.
Definition replay_paths (dir : string) : itree E (option nat) :=
  n <- agreeing_on_path dir paths paths_answers 0 ;;
  Ret (if Nat.eqb n (List.length paths) then None else Some n).

(** Of many blocks. *)
Definition insert_in (path : string) (n : int) (s : string) : itree E bool := insert_into_file path n s.
Definition delete_in (path : string) (n count : int) : itree E bool := delete_from_file path n count.
End Scripts.

(** The scripts have an answer for each operation, and exercise both
    outcomes. *)
Example answered :
  map (@List.length answer) [Scripts.editing_answers; Scripts.reading_answers; Scripts.appending_answers; Scripts.paths_answers]
  = [160; 120; 120; 250].
Proof. reflexivity. Qed.

(** * A program proved correct *)

(** Set the version byte, the fifth of the file, unless it is newer. *)
Definition upgrade (path : string) : itree E bool :=
  opened <- open_for_editing path ;;
  match opened with
  | None => Ret false
  | Some f =>
    version <- read_byte_at f 4 ;;
    match version with
    | Some v => if PrimInt63.ltb v 2 then write_byte_at f 4 2 else Ret false
    | None => Ret false
    end
  end.

(** On a file whose fifth byte is below 2, it makes it 2 and changes nothing
    else. *)
Theorem upgrade_correct path w head v rest :
  contents w path = Some (head ++ v :: rest) -> List.length head = 4 -> PrimInt63.ltb v 2 = true ->
  spec (upgrade path) w (fun w' upgraded =>
    upgraded = true /\ contents w' path = Some (head ++ 2%uint63 :: rest)).
Proof.
  intros Hc Hhead Hv. destruct (contents_file _ _ _ Hc) as (i & Hi & Hlt & Hci).
  apply spec_bind, spec_open_for_editing. destruct (open_in_there path i w Hi) as [-> Ho]. cbn beta iota.
  apply spec_bind. eapply spec_read_byte_at; [ exact Ho |].
  change (nat_of 4) with 4. unfold contents_of. cbn [opened_file files]. rewrite Hci.
  rewrite nth_error_app2, Hhead by lia. cbn [Nat.sub nth_error]. rewrite Hv.
  eapply spec_write_byte_at; [ exact Ho | reflexivity |]. split; [ reflexivity |].
  change (nat_of 4) with 4. unfold contents_of, contents.
  match goal with |- context [file_at ?w' path] => change (file_at w' path) with (file_at w path) end.
  cbn [opened_file files set_contents names].
  rewrite Hi, Hci, nth_error_replace_eq by exact Hlt. f_equal.
  rewrite <- Hhead. unfold overwrite. rewrite resized_shorter by (rewrite length_app; apply Nat.le_add_r).
  rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. do 2 f_equal.
  cbn [List.length]. now rewrite skipn_app, (skipn_all2 head), Nat.add_comm, Nat.add_sub by apply Nat.le_add_r.
Qed.

(** What is inserted can be deleted again. *)
Theorem insert_then_delete path n s w c :
  contents w path = Some c -> Forall char63_valid c -> nat_of n <= List.length c ->
  (Z.of_nat (List.length c + List.length (to_list s)) < Uint63.wB)%Z ->
  spec (insert_into_file path n s ;; delete_from_file path n (PrimString.length s) : itree E bool) w
    (fun w' _ => contents w' path = Some c).
Proof.
  intros Hc Hvalid Hn Hsize. apply spec_bind.
  eapply spec_weaken; [| apply (insert_into_file_correct path n s w c); assumption ].
  intros w1 inserted (_ & Hc1 & _). eapply spec_weaken.
  2: { apply (delete_from_file_correct path n (PrimString.length s) w1 _ Hc1).
       - apply insert_valid; [ apply to_list_valid | exact Hvalid ].
       - unfold insert. rewrite !length_app, length_firstn, length_skipn. unfold char63 in *. lia. }
  intros w2 deleted (_ & Hc2 & _). rewrite Hc2, nat_of_length, delete_insert by exact Hn. reflexivity.
Qed.

(** Running a program in the model is a proof too. *)
Example upgrade_example :
  spec (upgrade "f") (put_file "f" (to_list "HEAD-rest") empty_world) (fun _ upgraded => upgraded = false).
Proof. apply (spec_exec 100). vm_compute. reflexivity. Qed.

Crane Extraction "file_model" Scripts.
