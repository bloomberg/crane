(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Byte-level file effects ([Mapping.Std.File]): each operation alone, and small
    programs that edit files in place. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO Mapping.Std.File.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Set Crane Loopify.

Module FileBytes.

Definition E := fileHandleE +' fileSystemE +' consoleE.
Crane Extract Skip E.

(** * The operations, one at a time *)

Definition reading (path : string) : itree E (option file_handle) := open_for_reading path.
Definition editing (path : string) : itree E (option file_handle) := open_for_editing path.
Definition appending (path : string) : itree E (option file_handle) := open_for_appending path.
Definition creating (path : string) : itree E (option file_handle) := create_file path.
Definition creating_new (path : string) : itree E (option file_handle) := create_new_file path.
Definition closing (f : file_handle) : itree E unit := close_file f.

Definition tell (f : file_handle) : itree E int := position f.
Definition length_of (f : file_handle) : itree E int := file_length f.
Definition go_to (f : file_handle) (n : int) : itree E bool := seek_to f n.
Definition go_from_end (f : file_handle) (n : int) : itree E bool := seek_from_end f n.
Definition go_on (f : file_handle) (n : int) : itree E bool := skip_forward f n.
Definition go_back (f : file_handle) (n : int) : itree E bool := skip_back f n.

Definition next (f : file_handle) : itree E (option int) := read_byte f.
Definition peek (f : file_handle) : itree E (option int) := peek_byte f.
Definition take (f : file_handle) (n : int) : itree E string := read_bytes f n.
Definition line (f : file_handle) : itree E (option string) := read_line f.
Definition put (f : file_handle) (b : int) : itree E bool := write_byte f b.
Definition write (f : file_handle) (s : string) : itree E bool := write_bytes f s.

Definition next_at (f : file_handle) (n : int) : itree E (option int) := read_byte_at f n.
Definition take_at (f : file_handle) (n count : int) : itree E string := read_bytes_at f n count.
Definition put_at (f : file_handle) (n b : int) : itree E bool := write_byte_at f n b.
Definition write_at (f : file_handle) (n : int) (s : string) : itree E bool := write_bytes_at f n s.

Definition size (path : string) : itree E (option int) := file_size path.
Definition resize (path : string) (n : int) : itree E bool := resize_file path n.
Definition copy (source target : string) : itree E bool := copy_file source target.
Definition rename (source target : string) : itree E bool := rename_file source target.

(** Results nothing reads, and events performed directly. *)
Definition replace_first (f : file_handle) (b : int) : itree E unit :=
  seek_to f 0 ;;
  write_byte f b ;;
  embed (SeekTo f 0) ;;
  embed (SkipForward f 1) ;;
  Ret tt.

(** * Programs *)

(** Set the version byte, the fifth of the file, unless it is newer: the
    example of [Effect/File.v]. *)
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

(** Exclusive-or each of the next [fuel] bytes with [key], each in its place. *)
Fixpoint mask_from (fuel : nat) (f : file_handle) (key : int) (done : nat) : itree E nat :=
  match fuel with
  | O => Ret done
  | S fuel' =>
    byte <- read_byte f ;;
    match byte with
    | None => Ret done
    | Some b =>
      skip_back f 1 ;;
      write_byte f (PrimInt63.lxor b key) ;;
      mask_from fuel' f key (S done)
    end
  end.

(** Reverse the bytes numbered [low] to [high - 1], swapping from both ends. *)
Fixpoint reverse_between (fuel : nat) (f : file_handle) (low high : int) : itree E unit :=
  match fuel with
  | O => Ret tt
  | S fuel' =>
    if PrimInt63.leb high (PrimInt63.add low 1) then Ret tt
    else
      let last := PrimInt63.sub high 1 in
      first_byte <- read_byte_at f low ;;
      last_byte <- read_byte_at f last ;;
      match first_byte, last_byte with
      | Some a, Some b =>
        write_byte_at f low b ;;
        write_byte_at f last a ;;
        reverse_between fuel' f (PrimInt63.add low 1) last
      | _, _ => Ret tt
      end
  end.

Definition reverse_file (path : string) (fuel : nat) : itree E bool :=
  opened <- open_for_editing path ;;
  match opened with
  | None => Ret false
  | Some f =>
    n <- file_length f ;;
    reverse_between fuel f 0 n ;;
    Ret true
  end.

(** The lines of a file, at most [fuel]. *)
Fixpoint lines_from (fuel : nat) (f : file_handle) : itree E (list string) :=
  match fuel with
  | O => Ret []
  | S fuel' =>
    next_line <- read_line f ;;
    match next_line with
    | None => Ret []
    | Some l => rest <- lines_from fuel' f ;; Ret (l :: rest)
    end
  end.

(** A little-endian number of two bytes, at [n]. *)
Definition read_u16_at (f : file_handle) (n : int) : itree E (option int) :=
  low <- read_byte_at f n ;;
  high <- read_byte_at f (PrimInt63.add n 1) ;;
  Ret match low, high with
      | Some l, Some h => Some (PrimInt63.add l (PrimInt63.mul 256 h))
      | _, _ => None
      end.

End FileBytes.

Crane Extraction "file_bytes" FileBytes.
