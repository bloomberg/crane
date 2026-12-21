(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   IO effect events for the BDE flavor.

   Re-exports shared definitions from [IODefs.v] and adds C++ extraction
   mappings targeting BDE ([bsl::]).
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Monads.IODefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp IOCpp.
Local Open Scope pstring_scope.

(** [get_line]: a line of [bsl::cin], without its newline. *)
Definition get_line_body : list Stmt :=
  [Declare "line" ResultType [];
   Do (Call "bsl::getline" [] [Verbatim "bsl::cin"; Var "line"]);
   Return (Var "line")].

(** [read]: the whole file at [path], or the empty string and a message on
    [bsl::cerr] if it cannot be opened.  The file is closed before the
    statements after it run, as is one written. *)
Definition read_file_body (path : Term) : list Stmt :=
  let chars args := Build (Apply "bsl::istreambuf_iterator" [TypeArg (Name "char")]) args in
  [Declare "contents" ResultType [];
   Block
     [Declare "file" (Name "bsl::ifstream") [path];
      If (Var "file")
        [Do (Method (Var "contents") "assign" [chars [Var "file"]%list; chars []%list])]
        [Do (Binop Shl (Binop Shl (Binop Shl (Verbatim "bsl::cerr") (StringLit "Failed to open file ")) path)
               (Verbatim "'\n'"))]];
   Return (Var "contents")].

(** [write_file]: truncate and write through a [bsl::ofstream]. *)
Definition write_file_body (path content : Term) : list Stmt :=
  [Block [Declare "file" (Name "bsl::ofstream") [path]; Do (Binop Shl (Var "file") content)]].

(** [append_file]: write through a [bsl::ofstream] in append mode. *)
Definition append_file_body (path content : Term) : list Stmt :=
  [Block [Declare "file" (Name "bsl::ofstream") [path; Verbatim "bsl::ios::app"]; Do (Binop Shl (Var "file") content)]].

(** [consoleE] events on [bsl::cout] and [bsl::cin]. *)
#[export] Instance consoleE_mapping (T : Type) : TypeMapping (consoleE T) :=
  event_family ["bsl_iostream.h"]
    [event (Ref (@Print)) "bsl::cout << %a0";
     event (Ref (@PrintEndline)) "bsl::cout << %a0 << '\n'";
     event_statements (Ref (@GetLine)) get_line_body;
     event_statements (Ref (@TryGetLine)) (try_get_line_body "bsl")].

(** [fileE] events: [bsl] streams for contents,
    [bdls::FilesystemUtil] for existence and removal. *)
#[export] Instance fileE_mapping (T : Type) : TypeMapping (fileE T) :=
  event_family ["fstream"; "bsl_iostream.h"; "bdls_filesystemutil.h"]
    [event_statements (Ref (@ReadFile)) (read_file_body (Arg "0"));
     event_statements (Ref (@WriteFile)) (write_file_body (Arg "0") (Arg "1"));
     event_statements (Ref (@AppendFile)) (append_file_body (Arg "0") (Arg "1"));
     event (Ref (@FileExists)) "bdls::FilesystemUtil::exists(%a0)";
     event (Ref (@RemoveFile)) "bdls::FilesystemUtil::remove(%a0)";
     event_statements (Ref (@TryReadFile)) (try_read_body "bsl" (Arg "0"));
     event_statements (Ref (@TryWriteFile)) (try_write_file_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@TryAppendFile)) (try_append_file_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@TryRemoveFile)) (try_remove_file_body (Arg "0"))].

(** [print] streams to [bsl::cout]. *)
#[export] Instance print_mapping : OperationMapping (Ref (@print)) :=
  effect_cpp ["bsl_iostream.h"] ["s"]
    (Structured (Binop Shl (Verbatim "bsl::cout") (Arg "s"))).
(** [print_endline] streams the string and
    ['\n'] to [bsl::cout], without flushing. *)
#[export] Instance print_endline_mapping : OperationMapping (Ref (@print_endline)) :=
  effect_cpp ["bsl_iostream.h"] ["s"]
    (Structured (Binop Shl (Binop Shl (Verbatim "bsl::cout") (Arg "s")) (Verbatim "'\n'"))).
(** [get_line] reads into the result with [bsl::getline]. *)
#[export] Instance get_line_mapping : OperationMapping (Ref (@get_line)) :=
  effect_cpp ["bsl_iostream.h"] []
    (Statements get_line_body).

(** [read]: the whole file, or the empty string and a message on [bsl::cerr]
    if it cannot be opened. *)
#[export] Instance read_mapping : OperationMapping (Ref (@read)) :=
  effect_cpp ["fstream"; "bsl_iostream.h"] ["path"]
    (Statements (read_file_body (Arg "path"))).

(** [write_file] truncates and writes through a [bsl::ofstream]. *)
#[export] Instance write_file_mapping : OperationMapping (Ref (@write_file)) :=
  effect_cpp ["fstream"] ["path"; "content"]
    (Statements (write_file_body (Arg "path") (Arg "content"))).

(** [append_file] writes through a [bsl::ofstream] in append mode. *)
#[export] Instance append_file_mapping : OperationMapping (Ref (@append_file)) :=
  effect_cpp ["fstream"] ["path"; "content"]
    (Statements (append_file_body (Arg "path") (Arg "content"))).

(** [file_exists] is [bdls::FilesystemUtil::exists]. *)
#[export] Instance file_exists_mapping : OperationMapping (Ref (@file_exists)) :=
  effect_cpp ["bdls_filesystemutil.h"] ["path"]
    (Expr "bdls::FilesystemUtil::exists(%arg(path))").
(** [remove_file] is [bdls::FilesystemUtil::remove], ignoring failure. *)
#[export] Instance remove_file_mapping : OperationMapping (Ref (@remove_file)) :=
  effect_cpp ["bdls_filesystemutil.h"] ["path"]
    (Expr "bdls::FilesystemUtil::remove(%arg(path))").
(** [try_get_line] is [try_get_line_body]. *)
#[export] Instance try_get_line_mapping : OperationMapping (Ref (@try_get_line)) :=
  effect_cpp ["bsl_iostream.h"; "bsl_string.h"; "utility"] [] (Statements (try_get_line_body "bsl")).
(** [try_read] is [try_read_body]. *)
#[export] Instance try_read_mapping : OperationMapping (Ref (@try_read)) :=
  effect_cpp ["cstddef"; "filesystem"; "fstream"; "bsl_string.h"; "system_error"; "utility"] ["path"]
    (Statements (try_read_body "bsl" (Arg "path"))).
(** [try_write_file] is [try_write_file_body]. *)
#[export] Instance try_write_file_mapping : OperationMapping (Ref (@try_write_file)) :=
  effect_cpp ["fstream"] ["path"; "content"] (Statements (try_write_file_body "bsl" (Arg "path") (Arg "content"))).
(** [try_append_file] is [try_append_file_body]. *)
#[export] Instance try_append_file_mapping : OperationMapping (Ref (@try_append_file)) :=
  effect_cpp ["fstream"] ["path"; "content"] (Statements (try_append_file_body "bsl" (Arg "path") (Arg "content"))).
(** [try_remove_file] is [try_remove_file_body]. *)
#[export] Instance try_remove_file_mapping : OperationMapping (Ref (@try_remove_file)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"] (Statements (try_remove_file_body (Arg "path"))).
