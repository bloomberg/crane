(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The model of folders ([Model.Dir]) against the C++ that performs the
    same operations: a script of pseudo-random operations on a few paths,
    written in many ways, whose answers the model computes here, is run again
    on a real file system by the extracted program, which compares what each
    answers. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree.
From Crane Require Import Mapping.Std.IO Mapping.Std.File Mapping.Std.Dir Mapping.Std.Path Mapping.Std.TempFile.
From Crane Require Import Model.Dir.
Import ListNotations ITreeNotations.
Local Abbreviation length := List.length.
Local Open Scope itree_scope.
Set Crane Loopify.

Module DirModelTest.

Definition E := fileHandleE +' fileSystemE +' fileE +' dirE +' pathE +' tempFileE.
Crane Extract Skip E.

Inductive answer : Set :=
| Did (b : bool)
| Number (n : option int)
| Text (s : string)
| Names (l : list string)
| Nothing.

Definition same_text (a b : string) : bool := match PrimString.compare a b with Eq => true | _ => false end.
Fixpoint same_texts (a b : list string) : bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => (same_text x y && same_texts a b)%bool
  | _, _ => false
  end.
Definition same (a b : answer) : bool :=
  match a, b with
  | Did x, Did y => Bool.eqb x y
  | Number (Some x), Number (Some y) => PrimInt63.eqb x y
  | Number None, Number None => true
  | Text x, Text y => same_text x y
  | Names x, Names y => same_texts x y
  | Nothing, Nothing => true
  | _, _ => false
  end.

Fixpoint put_in_order (x : string) (l : list string) : list string :=
  match l with
  | [] => [x]
  | y :: r => match PrimString.compare x y with Gt => y :: put_in_order x r | _ => x :: l end
  end.
Fixpoint in_order (l : list string) : list string :=
  match l with [] => [] | x :: l => put_in_order x (in_order l) end.

(** [s] with [@] for [root] where it starts with that: where the script runs
    is not the model's affair. *)
Definition within_root (root s : string) : string :=
  let n := PrimString.length root in
  if same_text (PrimString.sub s 0 n) root then PrimString.cat "@" (PrimString.sub s n (PrimInt63.sub (PrimString.length s) n))
  else s.

Inductive op : Set :=
| MakeFolder (p : string) | RemoveFolder (p : string) | Entries (p : string)
| Canon (p : string) | Rel (p : string) | Abs (p : string) | IsFolder (p : string) | IsFile (p : string)
| Exists_ (p : string) | Write_ (p s : string) | Append_ (p s : string) | Read_ (p : string) | Remove_ (p : string)
| Rename_ (p q : string) | Copy_ (p q : string) | Size (p : string) | New_ (p : string) | Open_ (p : string)
| TryEntries (p : string) | TryCanon (p : string) | TryRel (p : string) | TryAbs (p : string) | TryHere
| TryWrite (p s : string) | TryAppend (p s : string) | TryRead (p : string) | TryRemove (p : string).

Definition text (s : option string) : answer := match s with Some s => Text s | None => Nothing end.
Definition text_within (root : string) (s : option string) : answer :=
  match s with Some s => Text (within_root root s) | None => Nothing end.

(** Whether it was opened; it is closed. *)
Definition close_opened (o : option file_handle) : itree E answer :=
  match o with Some f => close_file f ;; Ret (Did true) | None => Ret (Did false) end.

Definition do_op (o : op) : itree E answer :=
  match o with
  | MakeFolder p => b <- create_directory p ;; Ret (Did b)
  | RemoveFolder p => b <- remove_directory p ;; Ret (Did b)
  | Entries p => l <- list_directory p ;; Ret (Names (in_order l))
  | Canon p => root <- canonical ".." ;; s <- canonical p ;; Ret (Text (within_root root s))
  | Rel p => s <- relative p ;; Ret (Text s)
  | Abs p => root <- canonical ".." ;; s <- absolute p ;; Ret (Text (within_root root s))
  | IsFolder p => b <- is_directory p ;; Ret (Did b)
  | IsFile p => b <- is_regular_file p ;; Ret (Did b)
  | Exists_ p => b <- file_exists p ;; Ret (Did b)
  | Write_ p s => write_file p s ;; b <- is_regular_file p ;; Ret (Did b)
  | Append_ p s => append_file p s ;; b <- is_regular_file p ;; Ret (Did b)
  | Read_ p => b <- is_regular_file p ;; if b : bool then s <- read p ;; Ret (Text s) else Ret (Did false)
  | Remove_ p => remove_file p ;; b <- file_exists p ;; Ret (Did b)
  | Rename_ p q => b <- rename_file p q ;; Ret (Did b)
  | Copy_ p q => b <- copy_file p q ;; Ret (Did b)
  | Size p => n <- file_size p ;; Ret (Number n)
  | New_ p => o <- create_new_file p ;; close_opened o
  | Open_ p => o <- open_for_appending p ;; close_opened o
  | TryEntries p => l <- try_list_directory p ;; Ret (match l with Some l => Names (in_order l) | None => Nothing end)
  | TryCanon p => root <- canonical ".." ;; s <- try_canonical p ;; Ret (text_within root s)
  | TryRel p => s <- try_relative p ;; Ret (text s)
  | TryAbs p => root <- canonical ".." ;; s <- try_absolute p ;; Ret (text_within root s)
  | TryHere => root <- canonical ".." ;; s <- try_current_path ;; Ret (text_within root s)
  | TryWrite p s => b <- try_write_file p s ;; Ret (Did b)
  | TryAppend p s => b <- try_append_file p s ;; Ret (Did b)
  | TryRead p => s <- try_read p ;; Ret (text s)
  | TryRemove p => b <- try_remove_file p ;; Ret (Did b)
  end.

(** * Scripts *)

Definition random (seed : int) : int :=
  PrimInt63.lsr (PrimInt63.add (PrimInt63.mul seed 6364136223846793005) 1442695040888963407) 1.
Definition below (n : nat) (seed : int) : nat := nat_of (PrimInt63.mod (PrimInt63.lsr seed 20) (int_of n)).

(** Three names in and above the current folder, [home], each reached in
    several ways. *)
Definition paths : list string :=
  ["a"; "b"; "c"; "a/b"; "a/c"; "a/b/c"; "b/a"; "b/c"; "a"; "b"; "c"; "a/b"; "a/c"; "a/b/c"; "b/a"; "b/c";
   "./a"; "../a"; "../home/a"; "../home/a/b"; "a//b"; "a/./b"; "a/../b"; "a/../a/b"; "a/b/../c"; "../b/c";
   "a/"; "a/b/"; "a/."; "a/b/.."; "."; ".."; ""; "../home"; "..."; "a/.b"; "../b/"; "./"; "c/../c"]%pstring.
Definition some_path (r : int) : string := nth (below (length paths) r) paths ""%pstring.

Definition some_op (r : int) : op :=
  let r1 := random r in
  let r2 := random r1 in
  let r3 := random r2 in
  let p := some_path r1 in
  let q := some_path r2 in
  let s := nth (below 3 r3) ["x"; ""; "some bytes"]%pstring ""%pstring in
  match below 44 r with
  | 0 | 1 | 2 | 3 | 4 => MakeFolder p
  | 5 => RemoveFolder p
  | 6 | 7 => Entries p
  | 8 | 9 => Canon p
  | 10 | 11 => Rel p
  | 12 => Abs p
  | 13 => IsFolder p
  | 14 => IsFile p
  | 15 => Exists_ p
  | 16 | 17 | 18 => Write_ p s
  | 19 => Append_ p s
  | 20 => Read_ p
  | 21 => Remove_ p
  | 22 | 23 | 24 | 25 => Rename_ p q
  | 26 => Copy_ p q
  | 27 => Size p
  | 28 => New_ p
  | 29 => TryEntries p
  | 30 => TryCanon p
  | 31 => TryRel p
  | 32 => TryAbs p
  | 33 => TryHere
  | 34 | 35 => TryWrite p s
  | 36 | 37 => TryAppend p s
  | 38 | 39 | 40 => TryRead p
  | 41 | 42 => TryRemove p
  | _ => Open_ p
  end.

(** In [/work/home]. *)
Definition home : world :=
  let work := [to_list "work"] in
  let here := to_list "home" :: work in
  set_folders [here; work]
    {| names := []; files := []; handles := [];
       place := {| folders := []; current := here; temporary := "/"; luck := fun n => n |} |}.

(** Only the operations of which the model promises an answer. *)
Fixpoint script (n : nat) (seed : int) (w : world) : list (op * answer) :=
  match n with
  | O => []
  | S n =>
    let o := some_op seed in
    let seed := random (random (random (random (random seed)))) in
    match exec 100 (do_op o) w with
    | Some (w, a) => (o, a) :: script n seed w
    | None => script n seed w
    end
  end.
Definition scripts : list (list (op * answer)) :=
  Eval vm_compute in map (fun i => script 160 (random (int_of i)) home) (seq 1 16).

Fixpoint replay_from (l : list (op * answer)) (n : nat) : itree E (option nat) :=
  match l with
  | [] => Ret None
  | (o, a) :: l => b <- do_op o ;; if same a b then replay_from l (S n) else Ret (Some n)
  end.
(** Run the script numbered [i], in an empty folder [home] in one that has
    nothing else: the number of the first operation that answers otherwise
    than the model, if one does. *)
Definition replay (i : nat) : itree E (option nat) := replay_from (nth i scripts []) 0.
Definition script_count : nat := length scripts.

End DirModelTest.

Module Scripts.
Import DirModelTest.
Definition replay := replay.
Definition script_count := script_count.
End Scripts.

Crane Extraction "dir_model" Scripts.
