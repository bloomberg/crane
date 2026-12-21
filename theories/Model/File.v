(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   A pure model of files: what the events of [Effect/File.v] and [Effect/IO.v] do to
   a [world], an ordinary value holding the files there are and those that are
   open.  [Model/Spec.v] runs a program in it, and [Model/FileSpec.v] has the rules to
   prove programs correct with.

   The files are in a tree of folders, and a path leads to one from the root
   or from the current folder, as it does in POSIX.  [Model/Dir.v] adds the
   events on the folders themselves.

   What the model leaves out:
   - Nothing fails for want of space or permission, or because of another
     process: an operation fails only for a reason the model has, as a file
     that is not there or a handle that is closed.  So a theorem says what a
     program does when the machine does its part.
   - There are no links.  A file has one path, but for the [.], [..] and [//]
     it may be written with; and names that are different strings name
     different files, as they do not on a disk that ignores case.
   - A path or a name can be too long for the system, and one with a zero byte
     ends there: the model takes it as it is.
   - A handle always reads what was last written, while a real one may answer
     with bytes it read before another handle changed them.
   - Lines and whole files are read as they are up to [PrimString.max_length]
     bytes, all that a [string] of Rocq's holds.

   It promises nothing of what is done differently from one system to another,
   as reading a folder as if it were a file: there the event has no answer,
   and a program that does so satisfies no specification.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString.
From Crane Require Import Monad.ITree Effect.IO Effect.File.
From Crane Require Export Model.Base.
Import ListNotations.
Local Abbreviation length := List.length.

(** * Worlds *)

(** What a handle was opened for. *)
Variant access : Set := Reading | Editing | Appending.

(** An open file: which it is, where the cursor is, and what may be done. *)
Record open_file : Set := { opened_file : nat; cursor : int; opened_for : access }.

(** Where something is: the names from the root, the innermost first. *)
Abbreviation location := (list bytes).
Fixpoint same_path (p q : location) : bool :=
  match p, q with
  | [], [] => true
  | a :: p, b :: q => (same_bytes a b && same_path p q)%bool
  | _, _ => false
  end.
(** Whether [q] is [p] or in it. *)
Fixpoint within (p q : location) : bool :=
  (same_path p q || match q with [] => false | _ :: q => within p q end)%bool.

(** The folders there are besides the root; the current one; the one for
    temporary files, as the system names it; and what the model leaves to
    luck, as the order that a folder is listed in. *)
Record tree : Type := {
  folders : list location;
  current : location;
  temporary : string;
  luck : nat -> nat
}.

(** The files, numbered, each with its contents; where each is that has
    one, the newest first; the handles, numbered, [None] once closed; and the
    folders.  A file and its handles outlive its name, as those of a removed
    file do. *)
Record world : Type := {
  names : list (location * nat);
  files : list bytes;
  handles : list (option open_file);
  place : tree
}.

(** No files, and only the root. *)
Definition empty_world : world :=
  {| names := []; files := []; handles := [];
     place := {| folders := []; current := []; temporary := "/"; luck := fun _ => 0 |} |}.

(** The file at [p]. *)
Fixpoint lookup_name (p : location) (l : list (location * nat)) : option nat :=
  match l with
  | [] => None
  | (q, i) :: l => if same_path p q then Some i else lookup_name p l
  end.
(** [l] without the path [p]. *)
Definition remove_name (p : location) (l : list (location * nat)) : list (location * nat) :=
  filter (fun qi => negb (same_path p (fst qi))) l.

(** * Paths *)

(** The names in a path as it is written, between its slashes. *)
Fixpoint split_path (c : bytes) : list bytes :=
  match c with
  | [] => [[]]
  | b :: c =>
    if PrimInt63.eqb b 47 then [] :: split_path c
    else match split_path c with
         | n :: l => (b :: n) :: l
         | [] => [[b]]
         end
  end.

(** Names that say where to look and not at what. *)
Inductive step : Set := Stay | Up | Into (n : bytes).
Definition step_of (n : bytes) : step :=
  match n with
  | [] => Stay
  | [a] => if PrimInt63.eqb a 46 then Stay else Into n
  | [a; b] => if (PrimInt63.eqb a 46 && PrimInt63.eqb b 46)%bool then Up else Into n
  | _ => Into n
  end.

Definition folder_in (t : tree) (p : location) : bool :=
  match p with [] => true | _ => existsb (same_path p) (folders t) end.

(** Where the names [l] lead from [here]: all but the last must be of
    folders. *)
Fixpoint walk (t : tree) (here : location) (l : list bytes) : option location :=
  match l with
  | [] => Some here
  | n :: l =>
    if folder_in t here
    then walk t (match step_of n with Stay => here | Up => tl here | Into n => n :: here end) l
    else None
  end.

(** Where a written path starts from. *)
Definition start_of (t : tree) (c : bytes) : location :=
  match c with b :: _ => if PrimInt63.eqb b 47 then [] else current t | [] => current t end.
(** Where a written path leads, whether or not anything is there. *)
Definition locate_in (t : tree) (s : string) : option location :=
  match to_list s with
  | [] => None
  | c => walk t (start_of t c) (split_path c)
  end.

Definition locate (w : world) (s : string) : option location := locate_in (place w) s.
Definition is_folder (w : world) (p : location) : bool := folder_in (place w) p.
(** Whether [s] leads to a folder. *)
Definition folder_at (w : world) (s : string) : bool :=
  match locate w s with Some p => is_folder w p | None => false end.
(** Whether [s] ends with a name, and not with [/], [.] or [..]. *)
Definition ends_with_name (s : string) : bool :=
  match step_of (last (split_path (to_list s)) []) with Into _ => true | _ => false end.

(** * Files *)

(** The number of the file at [path]. *)
Definition file_at (w : world) (path : string) : option nat :=
  match locate w path with Some p => lookup_name p (names w) | None => None end.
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
  {| names := names w; files := replace i c (files w); handles := handles w; place := place w |}.
(** [w] with [o] for the open file of [f]. *)
Definition set_opened (f : file_handle) (o : option open_file) (w : world) : world :=
  let (number) := f in {| names := names w; files := files w; handles := replace number o (handles w); place := place w |}.
(** Where a file could be made for [path]: not where a folder is, nor in one
    that is not there. *)
Definition room_at (w : world) (path : string) : option location :=
  match locate w path with
  | Some p => if is_folder w p then None else Some p
  | None => None
  end.
(** [w] with a new file at [p], of contents [c]. *)
Definition new_file (p : location) (c : bytes) (w : world) : world :=
  {| names := (p, length (files w)) :: names w; files := files w ++ [c]; handles := handles w; place := place w |}.
(** The same where [path] leads, if there is room for a file. *)
Definition add_file (path : string) (c : bytes) (w : world) : world :=
  match room_at w path with Some p => new_file p c w | None => w end.
(** [w] with contents [c] for the file at [path], created if there is none
    and there can be. *)
Definition put_file (path : string) (c : bytes) (w : world) : world :=
  match file_at w path with
  | Some i => set_contents i c w
  | None => add_file path c w
  end.

(** * Bytes and positions *)

(** [c] made [n] bytes long: cut, or with zeros after it. *)
Definition resized (n : nat) (c : bytes) : bytes := firstn n c ++ repeat 0%uint63 (n - length c).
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

(** * Events *)

(** The handle numbered as the next. *)
Definition next_handle (w : world) : file_handle := model_handle (length (handles w)).
(** Open the file at [path], if there is one. *)
Definition open_in (path : string) (a : access) (w : world) : world * option file_handle :=
  match file_at w path with
  | None => (w, None)
  | Some i =>
    let o := {| opened_file := i; cursor := 0; opened_for := a |} in
    ({| names := names w; files := files w; handles := handles w ++ [Some o]; place := place w |}, Some (next_handle w))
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

(** The events of an open file. *)
Definition perform_fileHandleE {T} (e : fileHandleE T) : world -> world * T :=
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
(** Some systems open a folder as a file. *)
Definition promised_fileHandleE {T} (e : fileHandleE T) (w : world) : bool :=
  match e with OpenForReading path => negb (folder_at w path) | _ => true end.
#[export] Instance fileHandleE_model : Modelled world fileHandleE :=
  promised (@promised_fileHandleE) (@perform_fileHandleE).

(** [w] with other paths for its files. *)
Definition set_names (l : list (location * nat)) (w : world) : world :=
  {| names := l; files := files w; handles := handles w; place := place w |}.
(** [w] with other folders. *)
Definition set_folders (l : list location) (w : world) : world :=
  {| names := names w; files := files w; handles := handles w;
     place := {| folders := l; current := current (place w); temporary := temporary (place w); luck := luck (place w) |} |}.

(** The names in the folder [p]. *)
Definition children (w : world) (p : location) : list bytes :=
  flat_map (fun q => match q with n :: q => if same_path q p then [n] else [] | [] => [] end)
    (folders (place w) ++ map fst (names w)).

(** What [x] becomes when [p] becomes [q]. *)
Fixpoint moved (p q x : location) : location :=
  if same_path x p then q else match x with [] => [] | n :: x => n :: moved p q x end.
(** Move the folder at [p], and all in it, to [q], where only an empty folder
    may be. *)
Definition rename_folder (p q : location) (w : world) : world * bool :=
  if negb (is_folder w p) then (w, false)
  else if same_path p q then (w, true)
  else
    match within p q, lookup_name q (names w), children w q with
    | false, None, [] =>
      (set_folders (map (moved p q) (filter (fun x => negb (same_path x q)) (folders (place w))))
         (set_names (map (fun xi => (moved p q (fst xi), snd xi)) (names w)) w), true)
    | _, _, _ => (w, false)
    end.

(** Whether the current folder stays what it is when what is at [path]
    goes. *)
Definition keeps_current (w : world) (path : string) : bool :=
  match locate w path with
  | Some p => negb (is_folder w p && within p (current (place w)))
  | None => true
  end.

(** The events of a file by its path. *)
Definition perform_fileSystemE {T} (e : fileSystemE T) : world -> world * T :=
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
    | Some i, None =>
      match room_at w target with Some p => (new_file p (contents_of w i) w, true) | None => (w, false) end
    end
  | RenameFile source target => fun w =>
    match locate w source, locate w target with
    | Some p, Some q =>
      match lookup_name p (names w) with
      | Some i =>
        if is_folder w q then (w, false)
        else (set_names ((q, i) :: remove_name q (remove_name p (names w))) w, true)
      | None => rename_folder p q w
      end
    | _, _ => (w, false)
    end
  end.
(** Systems differ on paths that do not end with a name, and on what becomes of
    a current folder that is moved or replaced. *)
Definition promised_fileSystemE {T} (e : fileSystemE T) (w : world) : bool :=
  match e with
  | RenameFile source target =>
    ends_with_name source && ends_with_name target && keeps_current w source && keeps_current w target
  | _ => true
  end%bool.
#[export] Instance fileSystemE_model : Modelled world fileSystemE :=
  promised (@promised_fileSystemE) (@perform_fileSystemE).

(** The file at [path] as a [string], if there is one that fits. *)
Definition whole_file (w : world) (path : string) : option string :=
  match contents w path with
  | Some c => if (Z.of_nat (length c) <=? Uint63.to_Z PrimString.max_length)%Z then Some (of_list c) else None
  | None => None
  end.
(** Whether there is a file at [path] or can be one. *)
Definition can_write (w : world) (path : string) : bool :=
  match file_at w path, room_at w path with None, None => false | _, _ => true end.
(** [w] with [s] after the contents of the file at [path]. *)
Definition append_to (path : string) (s : string) (w : world) : world :=
  put_file path (match contents w path with Some c => c | None => [] end ++ to_list s) w.
(** [w] without the file or empty folder at [path], and whether there was
    one. *)
Definition remove_at (path : string) (w : world) : world * bool :=
  match locate w path with
  | None => (w, false)
  | Some p =>
    if is_folder w p
    then match children w p with
         | [] => (set_folders (filter (fun x => negb (same_path x p)) (folders (place w))) w, true)
         | _ => (w, false)
         end
    else (set_names (remove_name p (names w)) w, match lookup_name p (names w) with Some _ => true | None => false end)
  end.

(** The events of [Effect/IO.v] on whole files. *)
Definition perform_fileE {T} (e : fileE T) : world -> world * T :=
  match e in fileE T return world -> world * T with
  | ReadFile path => fun w =>
    (w, match contents w path with Some c => of_list c | None => ""%pstring end)
  | WriteFile path s => fun w => (put_file path (to_list s) w, tt)
  | AppendFile path s => fun w => (append_to path s w, tt)
  | FileExists path => fun w =>
    (w, match file_at w path with Some _ => true | None => folder_at w path end)
  | RemoveFile path => fun w => (fst (remove_at path w), tt)
  | TryReadFile path => fun w => (w, whole_file w path)
  | TryWriteFile path s => fun w => (put_file path (to_list s) w, can_write w path)
  | TryAppendFile path s => fun w => (append_to path s w, can_write w path)
  | TryRemoveFile path => remove_at path
  end.
(** Reading a folder is an error on some systems, that nothing catches. *)
Definition promised_fileE {T} (e : fileE T) (w : world) : bool :=
  match e with
  | ReadFile path => negb (folder_at w path)
  | RemoveFile path | TryRemoveFile path => ends_with_name path && keeps_current w path
  | _ => true
  end%bool.
#[export] Instance fileE_model : Modelled world fileE := promised (@promised_fileE) (@perform_fileE).
