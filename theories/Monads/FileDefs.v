(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Byte-level file effects (flavor-independent).

   A file is opened once, giving a [file_handle], and then read and edited in
   place, a byte or a run of bytes at a time:

<<
   (* Set the version byte, the fifth of the file, unless it is newer. *)
   Definition upgrade (path : string) : itree fileHandleE bool :=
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
>>

   The model:
   - A file is a sequence of bytes, numbered from 0.  A byte is an [int] from
     0 to 255, and a run of bytes a [string], as in [PrimString].
   - A handle has one cursor, a position between two bytes.  Reading and
     writing both start there and leave it after the last byte they touched.
     [position] tells where it is and [seek_to] and its kin move it.  The
     operations whose names end in [_at] take a position instead, and leave
     the cursor where it was.
   - Writing overwrites the bytes after the cursor, and makes the file longer
     where it runs past the end.  Written past the end, the bytes skipped are
     zero.  Nothing is inserted: the bytes after those written stay in place.
     [insert_into_file] and [delete_from_file] move them.
   - A write that has returned can be seen by whoever reads the file next,
     through this handle or not.  There is nothing to flush.
   - Copies of a handle share its cursor.  The file is closed when the last
     copy is gone, or by [close_file].

   Nothing here raises an error.  An operation that can fail says so in its
   result ([None], [false], a string shorter than asked for), and leaves the
   handle usable.  A closed handle reads as an empty file and refuses the rest.

   Security note (CWE-22 / CWE-73): paths reach the operating system as they
   are given.  A program taking them from untrusted input must confine them
   itself: see the note in [IODefs.v].

   [FileModel.v] says what each operation does to a pure model of a file
   system, and [FileSpec.v] has the rules to prove programs correct in it.

   Contains the effect inductives, the operations, and the C++ that performs
   them, for the library in either namespace.  Flavor files ([File.v],
   [FileBDE.v]) re-export this module and add the extraction mappings.
*)
From Corelib Require Import PrimInt63 PrimString.
From Crane Require Extraction.
From Crane Require Import Monads.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.
Import ITreeNotations.
Local Open Scope itree_scope.

(** * Effects *)

(** An open file and the cursor in it: in C++ a file stream, in the model
    ([FileModel.v]) the number of one.  Only the model may build a handle or
    look inside one: a program doing so does not extract. *)
Inductive file_handle : Set := model_handle (number : nat).

(** Operations on open files; each is described at the function performing
    it, below. *)
Inductive fileHandleE : Type -> Type :=
| OpenForReading : string -> fileHandleE (option file_handle)
| OpenForEditing : string -> fileHandleE (option file_handle)
| OpenForAppending : string -> fileHandleE (option file_handle)
| CreateFile : string -> fileHandleE (option file_handle)
| CreateNewFile : string -> fileHandleE (option file_handle)
| CloseFile : file_handle -> fileHandleE unit
| Position : file_handle -> fileHandleE int
| FileLength : file_handle -> fileHandleE int
| SeekTo : file_handle -> int -> fileHandleE bool
| SeekFromEnd : file_handle -> int -> fileHandleE bool
| SkipForward : file_handle -> int -> fileHandleE bool
| SkipBack : file_handle -> int -> fileHandleE bool
| ReadByte : file_handle -> fileHandleE (option int)
| PeekByte : file_handle -> fileHandleE (option int)
| ReadBytes : file_handle -> int -> fileHandleE string
| ReadLine : file_handle -> fileHandleE (option string)
| WriteByte : file_handle -> int -> fileHandleE bool
| WriteBytes : file_handle -> string -> fileHandleE bool.

(** Operations on a file as a whole, by its path. *)
Inductive fileSystemE : Type -> Type :=
| FileSize : string -> fileSystemE (option int)
| ResizeFile : string -> int -> fileSystemE bool
| CopyFile : string -> string -> fileSystemE bool
| RenameFile : string -> string -> fileSystemE bool.

(** * Opening and closing

    [None] where the file cannot be opened.  The cursor starts at 0. *)

(** Open the file at [path], which must exist, to read it: every write
    through the handle fails. *)
Definition open_for_reading {E} `{fileHandleE -< E} (path : string) : itree E (option file_handle) :=
  embed (OpenForReading path).
(** Open the file at [path], which must exist, to read and write it. *)
Definition open_for_editing {E} `{fileHandleE -< E} (path : string) : itree E (option file_handle) :=
  embed (OpenForEditing path).
(** Open the file at [path], created if there is none, to read it and add to
    it: every write goes to the end of the file, wherever the cursor is. *)
Definition open_for_appending {E} `{fileHandleE -< E} (path : string) : itree E (option file_handle) :=
  embed (OpenForAppending path).
(** An empty file at [path], to read and write.  A file already there loses
    its contents. *)
Definition create_file {E} `{fileHandleE -< E} (path : string) : itree E (option file_handle) :=
  embed (CreateFile path).
(** An empty file at [path], to read and write, or [None] if there is a file
    there already. *)
Definition create_new_file {E} `{fileHandleE -< E} (path : string) : itree E (option file_handle) :=
  embed (CreateNewFile path).
(** Close the file, for every copy of the handle.  Closing twice is
    harmless. *)
Definition close_file {E} `{fileHandleE -< E} (f : file_handle) : itree E unit :=
  embed (CloseFile f).

(** * The cursor

    Those that move it say whether they did: a position before the start of
    the file is refused, and the cursor stays.  One past the end is not. *)

(** How many bytes there are before the cursor.  0 for a closed file, or one
    that has no positions, as a pipe. *)
Definition position {E} `{fileHandleE -< E} (f : file_handle) : itree E int :=
  embed (Position f).
(** How many bytes the file has.  The cursor stays. *)
Definition file_length {E} `{fileHandleE -< E} (f : file_handle) : itree E int :=
  embed (FileLength f).
(** Move to just before the byte numbered [n]. *)
Definition seek_to {E} `{fileHandleE -< E} (f : file_handle) (n : int) : itree E bool :=
  embed (SeekTo f n).
(** Move to just before the last [n] bytes; to the end, for 0. *)
Definition seek_from_end {E} `{fileHandleE -< E} (f : file_handle) (n : int) : itree E bool :=
  embed (SeekFromEnd f n).
(** Move [n] bytes on. *)
Definition skip_forward {E} `{fileHandleE -< E} (f : file_handle) (n : int) : itree E bool :=
  embed (SkipForward f n).
(** Move [n] bytes back. *)
Definition skip_back {E} `{fileHandleE -< E} (f : file_handle) (n : int) : itree E bool :=
  embed (SkipBack f n).

(** * Reading at the cursor *)

(** The next byte, or [None] at the end of the file. *)
Definition read_byte {E} `{fileHandleE -< E} (f : file_handle) : itree E (option int) :=
  embed (ReadByte f).
(** The next byte, or [None] at the end of the file.  The cursor stays. *)
Definition peek_byte {E} `{fileHandleE -< E} (f : file_handle) : itree E (option int) :=
  embed (PeekByte f).
(** The next [n] bytes: fewer where the file ends first, and never more than
    [PrimString.max_length] (16777211), the most a [string] holds. *)
Definition read_bytes {E} `{fileHandleE -< E} (f : file_handle) (n : int) : itree E string :=
  embed (ReadBytes f n).
(** The bytes up to the next newline, which is read and left out, or to the
    end of the file.  [None] if the cursor is at the end. *)
Definition read_line {E} `{fileHandleE -< E} (f : file_handle) : itree E (option string) :=
  embed (ReadLine f).

(** * Writing at the cursor

    [false] where the bytes were not all written. *)

(** Write one byte: [b] modulo 256. *)
Definition write_byte {E} `{fileHandleE -< E} (f : file_handle) (b : int) : itree E bool :=
  embed (WriteByte f b).
(** Write the bytes of [s]. *)
Definition write_bytes {E} `{fileHandleE -< E} (f : file_handle) (s : string) : itree E bool :=
  embed (WriteBytes f s).

(** * Reading and writing at a position

    The cursor is moved, and put back. *)

(** [act] with the cursor at [n], and then back where it was; [otherwise] if
    it cannot be moved there. *)
Definition at_position {E A} `{fileHandleE -< E} (f : file_handle) (n : int) (otherwise : A)
  (act : itree E A) : itree E A :=
  here <- position f ;;
  moved <- seek_to f n ;;
  if moved : bool then
    result <- act ;;
    seek_to f here ;;
    Ret result
  else Ret otherwise.
Crane Extraction Inline at_position.

(** The byte numbered [n], or [None] past the end. *)
Definition read_byte_at {E} `{fileHandleE -< E} (f : file_handle) (n : int) : itree E (option int) :=
  at_position f n None (read_byte f).
(** The [count] bytes from the one numbered [n]: fewer where the file ends
    first ([read_bytes]). *)
Definition read_bytes_at {E} `{fileHandleE -< E} (f : file_handle) (n count : int) : itree E string :=
  at_position f n ""%pstring (read_bytes f count).
(** Overwrite the byte numbered [n] by [b] modulo 256. *)
Definition write_byte_at {E} `{fileHandleE -< E} (f : file_handle) (n b : int) : itree E bool :=
  at_position f n false (write_byte f b).
(** Overwrite the bytes from the one numbered [n] by those of [s]. *)
Definition write_bytes_at {E} `{fileHandleE -< E} (f : file_handle) (n : int) (s : string) : itree E bool :=
  at_position f n false (write_bytes f s).

(** * Whole files *)

(** How many bytes the file at [path] has, or [None] if there is none. *)
Definition file_size {E} `{fileSystemE -< E} (path : string) : itree E (option int) :=
  embed (FileSize path).
(** Make the file at [path] [n] bytes long, dropping bytes from its end or
    adding zeros there.  [false] if it could not be. *)
Definition resize_file {E} `{fileSystemE -< E} (path : string) (n : int) : itree E bool :=
  embed (ResizeFile path n).
(** Copy the file at [source] to [target], replacing a file there.  [false]
    if it could not be. *)
Definition copy_file {E} `{fileSystemE -< E} (source target : string) : itree E bool :=
  embed (CopyFile source target).
(** Move the file at [source] to [target], replacing a file there.  [false]
    if it could not be, as from one disk to another. *)
Definition rename_file {E} `{fileSystemE -< E} (source target : string) : itree E bool :=
  embed (RenameFile source target).

(** * Moving bytes

    Files only grow and shrink at their end, so these rewrite all that comes
    after the place they change, a block at a time and in place: stopped
    halfway, they leave the file with part of it moved.  They open the file
    themselves, and a handle already open on it may still answer with bytes it
    read before. *)

(** How many bytes are moved at a time. *)
Definition block_size : int := 65536.

(** One step of moving the bytes numbered [n] to [stop - 1] of [f] on by [gap],
    from the last block to the first, so that none is overwritten before it is
    read.  Answers with the [stop] of the next step, or whether all were
    moved. *)
Definition move_up {E} `{fileHandleE -< E} (f : file_handle) (n gap stop : int) : itree E (int + bool) :=
  if PrimInt63.leb stop n then Ret (inr true)
  else
    let start := if PrimInt63.leb (PrimInt63.sub stop n) block_size then n else PrimInt63.sub stop block_size in
    block <- read_bytes_at f start (PrimInt63.sub stop start) ;;
    written <- write_bytes_at f (PrimInt63.add start gap) block ;;
    Ret (if written : bool then inl start else inr false).

(** One step of moving the bytes numbered [start] to [length - 1] of [f] back
    by [gap], from the first block to the last. *)
Definition move_down {E} `{fileHandleE -< E} (f : file_handle) (gap length start : int) : itree E (int + bool) :=
  if PrimInt63.leb length start then Ret (inr true)
  else
    let count := if PrimInt63.leb (PrimInt63.sub length start) block_size then PrimInt63.sub length start else block_size in
    block <- read_bytes_at f start count ;;
    written <- write_bytes_at f (PrimInt63.sub start gap) block ;;
    Ret (if written : bool then inl (PrimInt63.add start count) else inr false).

(** Insert the bytes of [s] into the file at [path], before the byte numbered
    [n], which comes after them with all that follow it.  Past the end, the
    bytes between are zero.  [false] if there is no such file, or it could not
    all be written. *)
Definition insert_into_file {E} `{fileHandleE -< E} (path : string) (n : int) (s : string) : itree E bool :=
  opened <- open_for_editing path ;;
  match opened with
  | None => Ret false
  | Some f =>
    length <- file_length f ;;
    let gap := PrimString.length s in
    moved <- ITree.iter (fun stop => move_up f n gap stop) length ;;
    if moved : bool then
      written <- write_bytes_at f n s ;;
      close_file f ;;
      Ret written
    else close_file f ;; Ret false
  end.

(** Delete [count] bytes of the file at [path], from the one numbered [n], or
    as many as there are.  [false] if there is no such file, or it could not
    be changed. *)
Definition delete_from_file {E} `{fileHandleE -< E} `{fileSystemE -< E} (path : string) (n count : int)
  : itree E bool :=
  opened <- open_for_editing path ;;
  match opened with
  | None => Ret false
  | Some f =>
    length <- file_length f ;;
    if PrimInt63.leb length n then close_file f ;; Ret true
    else
      let gap := if PrimInt63.leb (PrimInt63.sub length n) count then PrimInt63.sub length n else count in
      moved <- ITree.iter (fun start => move_down f gap length start) (PrimInt63.add n gap) ;;
      close_file f ;;
      if moved : bool then resize_file path (PrimInt63.sub length gap) else Ret false
  end.

(** * The C++

    The statements performing each operation, on a shared [fstream] [f], [ns]
    being the namespace of the library, [std] or [bsl].

    A stream that has failed, or met the end of the file, refuses every
    operation until it is [clear]ed, so each starts by that.  A stream has one
    position for reading and writing, and must be positioned or flushed
    between the two: a write is preceded by the one and followed by the
    other, and a read by neither, so reading by the byte stays buffered. *)
Module FileCpp.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Section Bodies.
Variable ns : string.

(** The name [x] of the library. *)
Definition lib (x : string) : string := cat ns (cat "::" x).

(** The type of a handle: a shared stream, closed with its last owner. *)
Definition handle_type : TypeExpr := Apply (lib "shared_ptr") [TypeArg (Name (lib "fstream"))].

(** [f->m(args)]. *)
Definition on (f : Term) (m : string) (args : list Term) : Term := Method (Unop Deref f) m args.

(** The open mode of the flags [flags], and [binary]. *)
Definition mode (flags : list string) : Term :=
  List.fold_left (fun m x => Binop BitOr m (Verbatim (lib (cat "ios::" x)))) flags (Verbatim (lib "ios::binary")).

(** The result where [condition] holds, else none. *)
Definition some_if (condition value : Term) : Stmt :=
  Return (Cond condition (Build ResultType [value]) (Build ResultType [])).

(** Open [path] with the mode [flags], [allowed] being what else must hold. *)
Definition open_body (flags : list string) (allowed : Term -> Term) (path : Term) : list Stmt :=
  [Bind "file" (Call (lib "make_shared") [Name (lib "fstream")] [path; mode flags]);
   some_if (allowed (on (Var "file") "is_open" [])) (Var "file")].

(** A directory opens for reading, on some systems, and has no bytes. *)
Definition open_for_reading_body (path : Term) : list Stmt :=
  Declare "ec" (Name "std::error_code") []
  :: open_body ["in"]
       (fun is_open => Binop And is_open (Unop Not (Call "std::filesystem::is_directory" [] [path; Var "ec"]))) path.
Definition open_for_editing_body : Term -> list Stmt := open_body ["in"; "out"] (fun is_open => is_open).
(** Where the cursor of a file open for appending starts is the platform's
    choice: it is put at 0. *)
Definition open_for_appending_body (path : Term) : list Stmt :=
  [Bind "file" (Call (lib "make_shared") [Name (lib "fstream")] [path; mode ["in"; "out"; "app"]]);
   Do (on (Var "file") "seekg" [lit 0]);
   some_if (on (Var "file") "is_open" []) (Var "file")].
Definition create_file_body : Term -> list Stmt := open_body ["in"; "out"; "trunc"] (fun is_open => is_open).
Definition create_new_file_body : Term -> list Stmt :=
  open_body ["in"; "out"; "trunc"; "noreplace"] (fun is_open => is_open).

Definition close_file_body (f : Term) : list Stmt := [Do (on f "close" [])].

(** The stream's position, which is -1 where it has none. *)
Definition told (f : Term) : Term := Call (lib "max") [Int I64] [lit 0; on f "tellg" []].

Definition position_body (f : Term) : list Stmt :=
  [Do (on f "clear" []); Return (told f)].
Definition file_length_body (f : Term) : list Stmt :=
  [Do (on f "clear" []);
   Bind "here" (on f "tellg" []);
   Do (on f "seekg" [lit 0; Verbatim (lib "ios::end")]);
   Init "length" (Int I64) (told f);
   Do (on f "seekg" [Var "here"]);
   Return (Var "length")].

(** Move the position by [seekg] of [args]. *)
Definition seek_body (args : list Term) (f : Term) : list Stmt :=
  [Do (on f "clear" []); Do (on f "seekg" args); Return (on f "good" [])].
Definition seek_to_body (f n : Term) : list Stmt := seek_body [n] f.
Definition seek_from_end_body (f n : Term) : list Stmt :=
  seek_body [Unop Negate n; Verbatim (lib "ios::end")] f.
Definition skip_forward_body (f n : Term) : list Stmt := seek_body [n; Verbatim (lib "ios::cur")] f.
Definition skip_back_body (f n : Term) : list Stmt :=
  seek_body [Unop Negate n; Verbatim (lib "ios::cur")] f.

(** The byte the method [m] answers with, which is [EOF] at the end. *)
Definition byte_body (m : string) (f : Term) : list Stmt :=
  [Do (on f "clear" []);
   Init "byte" (Name "int") (on f m []);
   some_if (Binop NotEqual (Var "byte") (Verbatim "EOF")) (Var "byte")].

Definition read_bytes_body (f n : Term) : list Stmt :=
  [Declare "bytes" ResultType
     [to_size (Call (lib "min") [Int I64] [n; IntLit I64 16777211]); Verbatim "'\0'"];
   Do (on f "clear" []);
   Do (on f "read" [Method (Var "bytes") "data" []; Method (Var "bytes") "size" []]);
   Do (Method (Var "bytes") "resize" [to_size (on f "gcount" [])]);
   Return (Var "bytes")].
Definition read_line_body (f : Term) : list Stmt :=
  [Declare "line" (Name (lib "string")) [];
   Do (on f "clear" []);
   some_if (Call (lib "getline") [] [Unop Deref f; Var "line"]) (Call "std::move" [] [Var "line"])].

(** Write by the method [m] of [args].  A stream that could not write, being
    open for reading or the disk full, may keep the bytes to try them again,
    and refuse to move until it has: a read has it drop them. *)
Definition write_body (m : string) (args : list Term) (f : Term) : list Stmt :=
  [Do (on f "clear" []);
   Do (on f "seekp" [lit 0; Verbatim (lib "ios::cur")]);
   Do (on f m args);
   Do (on f "flush" []);
   Init "written" ResultType (on f "good" []);
   If (Unop Not (Var "written")) [Do (on f "clear" []); Do (on f "peek" [])] [];
   Return (Var "written")].
Definition write_byte_body (f b : Term) : list Stmt := write_body "put" [wrap Char b] f.
Definition write_bytes_body (f s : Term) : list Stmt :=
  write_body "write" [Method s "data" []; Method s "size" []] f.

End Bodies.

(** Files by their paths, through [std::filesystem] in both flavours, whose
    operations report errors in [ec]. *)
Definition file_size_body (path : Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Bind "size" (Call "std::filesystem::file_size" [] [path; Var "ec"]);
   some_if (Unop Not (Var "ec")) (exact I64 (Var "size"))].
Definition succeeds (operation : string) (args : list Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Do (Call operation [] (args ++ [Var "ec"])%list);
   Return (Unop Not (Var "ec"))].
Definition resize_file_body (path n : Term) : list Stmt := succeeds "std::filesystem::resize_file" [path; n].
Definition copy_file_body (source target : Term) : list Stmt :=
  succeeds "std::filesystem::copy_file" [source; target; Verbatim "std::filesystem::copy_options::overwrite_existing"].
Definition rename_file_body (source target : Term) : list Stmt :=
  succeeds "std::filesystem::rename" [source; target].

End FileCpp.
