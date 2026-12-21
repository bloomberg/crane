(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Byte-level file effects for the BDE flavor.

   Re-exports shared definitions from [FileDefs.v], which describes them, and
   adds C++ extraction mappings: a handle is a shared [bsl::fstream], and
   whole files go through [std::filesystem].
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Monads.FileDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp FileCpp.
Local Open Scope pstring_scope.

(** A handle is a shared stream: its copies have one cursor, and the last
    one gone closes the file. *)
#[export] Instance file_handle_mapping : TypeMapping file_handle :=
  value_type ["bsl_fstream.h"; "bsl_memory.h"] (handle_type "bsl") UnknownCopy.

(** The headers of what an open file is given or answers with. *)
Definition handle_headers : list PrimString.string :=
  ["bsl_algorithm.h"; "bsl_cstddef.h"; "bsl_cstdio.h"; "filesystem"; "bsl_fstream.h"; "bsl_ios.h"; "bsl_memory.h"; "bsl_string.h"; "system_error"; "bsl_utility.h"].

(** [fileHandleE] events, by the statements of [FileCpp]. *)
#[export] Instance fileHandleE_mapping (T : Type) : TypeMapping (fileHandleE T) :=
  event_family handle_headers
    [event_statements (Ref (@OpenForReading)) (open_for_reading_body "bsl" (Arg "0"));
     event_statements (Ref (@OpenForEditing)) (open_for_editing_body "bsl" (Arg "0"));
     event_statements (Ref (@OpenForAppending)) (open_for_appending_body "bsl" (Arg "0"));
     event_statements (Ref (@CreateFile)) (create_file_body "bsl" (Arg "0"));
     event_statements (Ref (@CreateNewFile)) (create_new_file_body "bsl" (Arg "0"));
     event_statements (Ref (@CloseFile)) (close_file_body (Arg "0"));
     event_statements (Ref (@Position)) (position_body "bsl" (Arg "0"));
     event_statements (Ref (@FileLength)) (file_length_body "bsl" (Arg "0"));
     event_statements (Ref (@SeekTo)) (seek_to_body (Arg "0") (Arg "1"));
     event_statements (Ref (@SeekFromEnd)) (seek_from_end_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@SkipForward)) (skip_forward_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@SkipBack)) (skip_back_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@ReadByte)) (byte_body "get" (Arg "0"));
     event_statements (Ref (@PeekByte)) (byte_body "peek" (Arg "0"));
     event_statements (Ref (@ReadBytes)) (read_bytes_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@ReadLine)) (read_line_body "bsl" (Arg "0"));
     event_statements (Ref (@WriteByte)) (write_byte_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@WriteBytes)) (write_bytes_body "bsl" (Arg "0") (Arg "1"))].

(** [fileSystemE] events, by the statements of [FileCpp]. *)
#[export] Instance fileSystemE_mapping (T : Type) : TypeMapping (fileSystemE T) :=
  event_family ["filesystem"; "system_error"]
    [event_statements (Ref (@FileSize)) (file_size_body (Arg "0"));
     event_statements (Ref (@ResizeFile)) (resize_file_body (Arg "0") (Arg "1"));
     event_statements (Ref (@CopyFile)) (copy_file_body (Arg "0") (Arg "1"));
     event_statements (Ref (@RenameFile)) (rename_file_body (Arg "0") (Arg "1"))].

(** [open_for_reading] is [open_for_reading_body]. *)
#[export] Instance open_for_reading_mapping : OperationMapping (Ref (@open_for_reading)) :=
  effect_cpp handle_headers ["path"]
    (Statements (open_for_reading_body "bsl" (Arg "path"))).
(** [open_for_editing] is [open_for_editing_body]. *)
#[export] Instance open_for_editing_mapping : OperationMapping (Ref (@open_for_editing)) :=
  effect_cpp handle_headers ["path"]
    (Statements (open_for_editing_body "bsl" (Arg "path"))).
(** [open_for_appending] is [open_for_appending_body]. *)
#[export] Instance open_for_appending_mapping : OperationMapping (Ref (@open_for_appending)) :=
  effect_cpp handle_headers ["path"]
    (Statements (open_for_appending_body "bsl" (Arg "path"))).
(** [create_file] is [create_file_body]. *)
#[export] Instance create_file_mapping : OperationMapping (Ref (@create_file)) :=
  effect_cpp handle_headers ["path"]
    (Statements (create_file_body "bsl" (Arg "path"))).
(** [create_new_file] is [create_new_file_body]. *)
#[export] Instance create_new_file_mapping : OperationMapping (Ref (@create_new_file)) :=
  effect_cpp handle_headers ["path"]
    (Statements (create_new_file_body "bsl" (Arg "path"))).
(** [close_file] is [close_file_body]. *)
#[export] Instance close_file_mapping : OperationMapping (Ref (@close_file)) :=
  effect_cpp handle_headers ["f"]
    (Statements (close_file_body (Arg "f"))).
(** [position] is [position_body]. *)
#[export] Instance position_mapping : OperationMapping (Ref (@position)) :=
  effect_cpp handle_headers ["f"]
    (Statements (position_body "bsl" (Arg "f"))).
(** [file_length] is [file_length_body]. *)
#[export] Instance file_length_mapping : OperationMapping (Ref (@file_length)) :=
  effect_cpp handle_headers ["f"]
    (Statements (file_length_body "bsl" (Arg "f"))).
(** [seek_to] is [seek_to_body]. *)
#[export] Instance seek_to_mapping : OperationMapping (Ref (@seek_to)) :=
  effect_cpp handle_headers ["f"; "n"]
    (Statements (seek_to_body (Arg "f") (Arg "n"))).
(** [seek_from_end] is [seek_from_end_body]. *)
#[export] Instance seek_from_end_mapping : OperationMapping (Ref (@seek_from_end)) :=
  effect_cpp handle_headers ["f"; "n"]
    (Statements (seek_from_end_body "bsl" (Arg "f") (Arg "n"))).
(** [skip_forward] is [skip_forward_body]. *)
#[export] Instance skip_forward_mapping : OperationMapping (Ref (@skip_forward)) :=
  effect_cpp handle_headers ["f"; "n"]
    (Statements (skip_forward_body "bsl" (Arg "f") (Arg "n"))).
(** [skip_back] is [skip_back_body]. *)
#[export] Instance skip_back_mapping : OperationMapping (Ref (@skip_back)) :=
  effect_cpp handle_headers ["f"; "n"]
    (Statements (skip_back_body "bsl" (Arg "f") (Arg "n"))).
(** [read_byte] is [f->get()]. *)
#[export] Instance read_byte_mapping : OperationMapping (Ref (@read_byte)) :=
  effect_cpp handle_headers ["f"]
    (Statements (byte_body "get" (Arg "f"))).
(** [peek_byte] is [f->peek()]. *)
#[export] Instance peek_byte_mapping : OperationMapping (Ref (@peek_byte)) :=
  effect_cpp handle_headers ["f"]
    (Statements (byte_body "peek" (Arg "f"))).
(** [read_bytes] is [read_bytes_body]. *)
#[export] Instance read_bytes_mapping : OperationMapping (Ref (@read_bytes)) :=
  effect_cpp handle_headers ["f"; "n"]
    (Statements (read_bytes_body "bsl" (Arg "f") (Arg "n"))).
(** [read_line] is [read_line_body]. *)
#[export] Instance read_line_mapping : OperationMapping (Ref (@read_line)) :=
  effect_cpp handle_headers ["f"]
    (Statements (read_line_body "bsl" (Arg "f"))).
(** [write_byte] is [write_byte_body]. *)
#[export] Instance write_byte_mapping : OperationMapping (Ref (@write_byte)) :=
  effect_cpp handle_headers ["f"; "b"]
    (Statements (write_byte_body "bsl" (Arg "f") (Arg "b"))).
(** [write_bytes] is [write_bytes_body]. *)
#[export] Instance write_bytes_mapping : OperationMapping (Ref (@write_bytes)) :=
  effect_cpp handle_headers ["f"; "s"]
    (Statements (write_bytes_body "bsl" (Arg "f") (Arg "s"))).
(** [file_size] is [file_size_body]. *)
#[export] Instance file_size_mapping : OperationMapping (Ref (@file_size)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (file_size_body (Arg "path"))).
(** [resize_file] is [resize_file_body]. *)
#[export] Instance resize_file_mapping : OperationMapping (Ref (@resize_file)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"; "n"]
    (Statements (resize_file_body (Arg "path") (Arg "n"))).
(** [copy_file] is [copy_file_body]. *)
#[export] Instance copy_file_mapping : OperationMapping (Ref (@copy_file)) :=
  effect_cpp ["filesystem"; "system_error"] ["source"; "target"]
    (Statements (copy_file_body (Arg "source") (Arg "target"))).
(** [rename_file] is [rename_file_body]. *)
#[export] Instance rename_file_mapping : OperationMapping (Ref (@rename_file)) :=
  effect_cpp ["filesystem"; "system_error"] ["source"; "target"]
    (Statements (rename_file_body (Arg "source") (Arg "target"))).
