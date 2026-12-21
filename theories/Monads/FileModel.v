(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   A pure model of files: what the events of [FileDefs.v] and [IODefs.v] do to
   a [world], an ordinary value holding the files there are and those that are
   open.  [run] interprets a program in it, and [exec] computes what [run]
   says, so that a program can be tried out inside Rocq.  [FileSpec.v] has the
   rules to prove programs correct with.

   What the model leaves out:
   - Nothing fails for want of space or permission, or because of another
     process: an operation fails only for a reason the model has, as a file
     that is not there or a handle that is closed.  So a theorem says what a
     program does when the machine does its part.
   - There are no directories.  A path is a name, equal to another when they
     are the same string, and a file can be created under any.
   - A handle always reads what was last written, while a real one may answer
     with bytes it read before another handle changed them.
   - Lines and whole files are read as they are up to [PrimString.max_length]
     bytes, all that a [string] of Rocq's holds.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString.
From ITree Require Import Basics.Basics Events.State.
From Crane Require Import Monads.ITree Monads.IODefs Monads.FileDefs.
Import ListNotations.
Local Abbreviation length := List.length.

(** * Worlds *)

(** The contents of a file: its bytes, each from 0 to 255. *)
Abbreviation bytes := (list int).

(** What a handle was opened for. *)
Variant access : Set := Reading | Editing | Appending.

(** An open file: which it is, where the cursor is, and what may be done. *)
Record open_file : Set := { opened_file : nat; cursor : int; opened_for : access }.

(** The files, numbered, each with its contents; the name of each that has
    one, the newest first; and the handles, numbered, [None] once closed.  A
    file and its handles outlive its name, as those of a removed file do. *)
Record world : Set := {
  names : list (string * nat);
  files : list bytes;
  handles : list (option open_file)
}.

(** No files. *)
Definition empty_world : world := {| names := []; files := []; handles := [] |}.

(** [l] with [x] for its element number [i], if it has one. *)
Fixpoint replace {A} (i : nat) (x : A) (l : list A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: l, O => x :: l
  | y :: l, S i => y :: replace i x l
  end.

(** The file named [path]. *)
Fixpoint lookup_name (path : string) (l : list (string * nat)) : option nat :=
  match l with
  | [] => None
  | (p, i) :: l => match PrimString.compare path p with Eq => Some i | _ => lookup_name path l end
  end.
(** [l] without the name [path]. *)
Definition remove_name (path : string) (l : list (string * nat)) : list (string * nat) :=
  filter (fun pi => match PrimString.compare path (fst pi) with Eq => false | _ => true end) l.

(** The number of the file at [path]. *)
Definition file_at (w : world) (path : string) : option nat := lookup_name path (names w).
(** The contents of the file numbered [i]. *)
Definition contents_of (w : world) (i : nat) : bytes := nth i (files w) [].
(** The contents of the file at [path]. *)
Definition contents (w : world) (path : string) : option bytes :=
  match file_at w path with Some i => nth_error (files w) i | None => None end.
(** The open file of a handle. *)
Definition opened (w : world) (f : file_handle) : option open_file :=
  let (number) := f in match nth_error (handles w) number with Some o => o | None => None end.

(** [w] with contents [c] for the file numbered [i]. *)
Definition set_contents (i : nat) (c : bytes) (w : world) : world :=
  {| names := names w; files := replace i c (files w); handles := handles w |}.
(** [w] with [o] for the open file of [f]. *)
Definition set_opened (f : file_handle) (o : option open_file) (w : world) : world :=
  let (number) := f in {| names := names w; files := files w; handles := replace number o (handles w) |}.
(** [w] with a new file at [path], of contents [c]. *)
Definition add_file (path : string) (c : bytes) (w : world) : world :=
  {| names := (path, length (files w)) :: names w; files := files w ++ [c]; handles := handles w |}.
(** [w] with contents [c] for the file at [path], created if there is none. *)
Definition put_file (path : string) (c : bytes) (w : world) : world :=
  match file_at w path with
  | Some i => set_contents i c w
  | None => add_file path c w
  end.

(** * Bytes and positions *)

(** The [nat] equal to [n]. *)
Definition nat_of (n : int) : nat := Z.to_nat (Uint63.to_Z n).
(** The [int] equal to [n], below 2^63. *)
Definition int_of (n : nat) : int := Uint63.of_Z (Z.of_nat n).

(** How many bytes a read asked for [n] may answer with: what a [string]
    holds. *)
Definition read_count (n : int) : nat :=
  nat_of (if PrimInt63.leb n PrimString.max_length then n else PrimString.max_length).

(** [c] made [n] bytes long: cut, or with zeros after it. *)
Definition resized (n : nat) (c : bytes) : bytes := firstn n c ++ repeat 0%uint63 (n - length c).
(** The [count] bytes of [c] from the one numbered [n], or as many as there
    are. *)
Definition slice (n count : nat) (c : bytes) : bytes := firstn count (skipn n c).
(** [c] with the bytes from the one numbered [n] overwritten by [new]. *)
Definition overwrite (n : nat) (new c : bytes) : bytes :=
  match new with
  | [] => c
  | _ => resized n c ++ new ++ skipn (n + length new) c
  end.
(** [c] with [new] before the byte numbered [n]. *)
Definition insert (n : nat) (new c : bytes) : bytes := firstn n c ++ new ++ skipn n c.
(** [c] without the [count] bytes from the one numbered [n]. *)
Definition delete (n count : nat) (c : bytes) : bytes := firstn n c ++ skipn (n + count) c.

(** The bytes of [c] before its first newline. *)
Fixpoint first_line (c : bytes) : bytes :=
  match c with
  | [] => []
  | b :: c => if PrimInt63.eqb b 10 then [] else b :: first_line c
  end.

(** * Events *)

(** The handle numbered as the next. *)
Definition next_handle (w : world) : file_handle := model_handle (length (handles w)).
(** Open the file at [path], if there is one. *)
Definition open_in (path : string) (a : access) (w : world) : world * option file_handle :=
  match file_at w path with
  | None => (w, None)
  | Some i =>
    let o := {| opened_file := i; cursor := 0; opened_for := a |} in
    ({| names := names w; files := files w; handles := handles w ++ [Some o] |}, Some (next_handle w))
  end.

(** [act] on the open file of [f] and its contents, [otherwise] if closed. *)
Definition with_opened {A} (f : file_handle) (w : world) (otherwise : A) (act : open_file -> bytes -> world * A)
  : world * A :=
  match opened w f with
  | None => (w, otherwise)
  | Some o => act o (contents_of w (opened_file o))
  end.

(** [w] with the cursor of [f], open as [o], at [n]. *)
Definition move_cursor (f : file_handle) (o : open_file) (n : int) (w : world) : world :=
  set_opened f (Some {| opened_file := opened_file o; cursor := n; opened_for := opened_for o |}) w.
(** Move the cursor of [f] to [target], if that is a position. *)
Definition seek (f : file_handle) (w : world) (target : open_file -> bytes -> Z) : world * bool :=
  with_opened f w false (fun o c =>
    let n := target o c in
    if ((0 <=? n)%Z && (n <? Uint63.wB)%Z)%bool then (move_cursor f o (Uint63.of_Z n) w, true) else (w, false)).
(** Write [new] at the cursor of [f], or at the end. *)
Definition write_in (f : file_handle) (w : world) (new : bytes) : world * bool :=
  with_opened f w false (fun o c =>
    match new, opened_for o with
    | [], _ => (w, true)
    | _, Reading => (w, false)
    | _, a =>
      let n := match a with Appending => length c | _ => nat_of (cursor o) end in
      (move_cursor f o (int_of (n + length new)) (set_contents (opened_file o) (overwrite n new c) w), true)
    end).

(** What an event of the family [E] does to the world, and its answer. *)
Class Modelled (E : Type -> Type) : Type := perform : forall T : Type, E T -> world -> world * T.
Arguments perform {E _ T} e w.

(** The events of an open file. *)
#[export] Instance fileHandleE_model : Modelled fileHandleE := fun T e =>
  match e in fileHandleE T return world -> world * T with
  | OpenForReading path => open_in path Reading
  | OpenForEditing path => open_in path Editing
  | OpenForAppending path => fun w =>
    open_in path Appending (match file_at w path with Some _ => w | None => add_file path [] w end)
  | CreateFile path => fun w => open_in path Editing (put_file path [] w)
  | CreateNewFile path => fun w =>
    match file_at w path with
    | Some _ => (w, None)
    | None => open_in path Editing (add_file path [] w)
    end
  | CloseFile f => fun w => (set_opened f None w, tt)
  | Position f => fun w => with_opened f w 0%uint63 (fun o _ => (w, cursor o))
  | FileLength f => fun w => with_opened f w 0%uint63 (fun _ c => (w, int_of (length c)))
  | SeekTo f n => fun w => seek f w (fun _ _ => Uint63.to_Z n)
  | SeekFromEnd f n => fun w => seek f w (fun _ c => Z.of_nat (length c) - Uint63.to_Z n)%Z
  | SkipForward f n => fun w => seek f w (fun o _ => Uint63.to_Z (cursor o) + Uint63.to_Z n)%Z
  | SkipBack f n => fun w => seek f w (fun o _ => Uint63.to_Z (cursor o) - Uint63.to_Z n)%Z
  | ReadByte f => fun w =>
    with_opened f w None (fun o c =>
      match nth_error c (nat_of (cursor o)) with
      | Some b => (move_cursor f o (PrimInt63.add (cursor o) 1) w, Some b)
      | None => (w, None)
      end)
  | PeekByte f => fun w => with_opened f w None (fun o c => (w, nth_error c (nat_of (cursor o))))
  | ReadBytes f n => fun w =>
    with_opened f w ""%pstring (fun o c =>
      let read := slice (nat_of (cursor o)) (read_count n) c in
      (move_cursor f o (PrimInt63.add (cursor o) (int_of (length read))) w, of_list read))
  | ReadLine f => fun w =>
    with_opened f w None (fun o c =>
      match skipn (nat_of (cursor o)) c with
      | [] => (w, None)
      | rest =>
        let line := first_line rest in
        let read := Nat.min (S (length line)) (length rest) in
        (move_cursor f o (PrimInt63.add (cursor o) (int_of read)) w, Some (of_list line))
      end)
  | WriteByte f b => fun w => write_in f w [PrimInt63.land b 255]
  | WriteBytes f s => fun w => write_in f w (to_list s)
  end.

(** The events of a file by its path. *)
#[export] Instance fileSystemE_model : Modelled fileSystemE := fun T e =>
  match e in fileSystemE T return world -> world * T with
  | FileSize path => fun w => (w, option_map (fun c => int_of (length c)) (contents w path))
  | ResizeFile path n => fun w =>
    match file_at w path with
    | None => (w, false)
    | Some i => (set_contents i (resized (nat_of n) (contents_of w i)) w, true)
    end
  | CopyFile source target => fun w =>
    match file_at w source, file_at w target with
    | None, _ => (w, false)
    | Some i, Some j =>
      (* A file is not copied to itself. *)
      if Nat.eqb i j then (w, false) else (set_contents j (contents_of w i) w, true)
    | Some i, None => (add_file target (contents_of w i) w, true)
    end
  | RenameFile source target => fun w =>
    match file_at w source with
    | None => (w, false)
    | Some i =>
      ({| names := (target, i) :: remove_name target (remove_name source (names w));
          files := files w; handles := handles w |}, true)
    end
  end.

(** The events of [IODefs.v] on whole files. *)
#[export] Instance fileE_model : Modelled fileE := fun T e =>
  match e in fileE T return world -> world * T with
  | ReadFile path => fun w =>
    (w, match contents w path with Some c => of_list c | None => ""%pstring end)
  | WriteFile path s => fun w => (put_file path (to_list s) w, tt)
  | AppendFile path s => fun w =>
    (put_file path (match contents w path with Some c => c | None => [] end ++ to_list s) w, tt)
  | FileExists path => fun w => (w, match file_at w path with Some _ => true | None => false end)
  | RemoveFile path => fun w =>
    ({| names := remove_name path (names w); files := files w; handles := handles w |}, tt)
  end.

(** An event of either of two families. *)
#[export] Instance sum_model {E F : Type -> Type} `{Modelled E} `{Modelled F} : Modelled (E +' F) := fun T e =>
  match e with
  | inl1 e => perform e
  | inr1 e => perform e
  end.

(** * Programs *)

Section Run.
Context {E : Type -> Type} `{Modelled E}.

(** Events as computations on the world, with none left to perform. *)
Definition handle_event : forall T, E T -> Monads.stateT world (itree void1) T :=
  fun T e w => ITreeDefinition.Ret (perform e w).

(** The program [t] in the world [w]: the world it leaves and its result, if
    it ends. *)
Definition run {A} (t : itree E A) (w : world) : itree void1 (world * A) :=
  interp_state handle_event t w.

(** [run], computed: [None] if [t] takes more than [fuel] steps. *)
Fixpoint exec {A} (fuel : nat) (t : itree E A) (w : world) : option (world * A) :=
  match fuel with
  | O => None
  | S fuel =>
    match observe t with
    | RetF a => Some (w, a)
    | TauF t => exec fuel t w
    | VisF e k => let (w, x) := perform e w in exec fuel (k x) w
    end
  end.

End Run.
