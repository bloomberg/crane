(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   IO effect events for the standard library flavor.

   Re-exports shared definitions from [IODefs.v] and adds C++ extraction
   mappings targeting the standard library ([std::]).
*)
From Crane Require Extraction.
From Corelib Require Import PrimString.
From Stdlib Require Import List.
From Crane Require Import Mapping.Std Mapping.Descriptor Mapping.Cpp.
From Crane Require Export Monads.IODefs.
Import ListNotations Crane.Cpp IOCpp.
Local Open Scope pstring_scope.

(** [get_line]: a line of [std::cin], without its newline. *)
Definition get_line_body : list Stmt :=
  [Declare "line" ResultType [];
   Do (Call "std::getline" [] [Verbatim "std::cin"; Var "line"]);
   Return (Var "line")].

(** [read]: the whole file at [path], or the empty string and a message on
    [std::cerr] if it cannot be opened.  The file is closed before the
    statements after it run, as is one written. *)
Definition read_file_body (path : Term) : list Stmt :=
  let chars args := Build (Apply "std::istreambuf_iterator" [TypeArg (Name "char")]) args in
  [Declare "contents" ResultType [];
   Block
     [Declare "file" (Name "std::ifstream") [path];
      If (Var "file")
        [Do (Method (Var "contents") "assign" [chars [Var "file"]%list; chars []%list])]
        [Do (Binop Shl (Binop Shl (Binop Shl (Verbatim "std::cerr") (StringLit "Failed to open file ")) path)
               (Verbatim "'\n'"))]];
   Return (Var "contents")].

(** [write_file]: truncate and write through a [std::ofstream]. *)
Definition write_file_body (path content : Term) : list Stmt :=
  [Block [Declare "file" (Name "std::ofstream") [path]; Do (Binop Shl (Var "file") content)]].

(** [append_file]: write through a [std::ofstream] in append mode. *)
Definition append_file_body (path content : Term) : list Stmt :=
  [Block [Declare "file" (Name "std::ofstream") [path; Verbatim "std::ios::app"]; Do (Binop Shl (Var "file") content)]].

(** [file_exists]/[remove_file] use the non-throwing [std::error_code] overload:
   the Rocq effects return plain [bool]/[unit] with no error channel, so an
   invalid, inaccessible, or raced path must not raise a [std::filesystem_error]
   that terminates the generated process (CWE-248 / CWE-755). *)
Definition file_exists_body (path : Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Return (Call "std::filesystem::exists" [] [path; Var "ec"])].
(** [remove_file]: [std::filesystem::remove], ignoring failure. *)
Definition remove_file_body (path : Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Do (Call "std::filesystem::remove" [] [path; Var "ec"])].

(** [consoleE] events on [std::cout] and [std::cin]. *)
#[export] Instance consoleE_mapping (X : Type) : TypeMapping (consoleE X) :=
  event_family ["iostream"]
    [event (Ref (@Print)) "std::cout << %a0";
     event (Ref (@PrintEndline)) "std::cout << %a0 << '\n'";
     event_statements (Ref (@GetLine)) get_line_body;
     event_statements (Ref (@TryGetLine)) (try_get_line_body "std")].

(** [fileE] events through [std::fstream] and
    [std::filesystem], by the statements above. *)
#[export] Instance fileE_mapping (X : Type) : TypeMapping (fileE X) :=
  event_family ["fstream"; "iostream"; "iterator"; "filesystem"; "system_error"]
    [event_statements (Ref (@ReadFile)) (read_file_body (Arg "0"));
     event_statements (Ref (@WriteFile)) (write_file_body (Arg "0") (Arg "1"));
     event_statements (Ref (@AppendFile)) (append_file_body (Arg "0") (Arg "1"));
     event_statements (Ref (@FileExists)) (file_exists_body (Arg "0"));
     event_statements (Ref (@RemoveFile)) (remove_file_body (Arg "0"));
     event_statements (Ref (@TryReadFile)) (try_read_body "std" (Arg "0"));
     event_statements (Ref (@TryWriteFile)) (try_write_file_body "std" (Arg "0") (Arg "1"));
     event_statements (Ref (@TryAppendFile)) (try_append_file_body "std" (Arg "0") (Arg "1"));
     event_statements (Ref (@TryRemoveFile)) (try_remove_file_body (Arg "0"))].

(** [print] streams to [std::cout]. *)
#[export] Instance print_mapping : OperationMapping (Ref (@print)) :=
  effect_cpp ["iostream"] ["s"] (Structured (Binop Shl (Verbatim "std::cout") (Arg "s"))).
(** [print_endline] streams the string and
    ['\n'] to [std::cout], without flushing. *)
#[export] Instance print_endline_mapping : OperationMapping (Ref (@print_endline)) :=
  effect_cpp ["iostream"] ["s"] (Structured (Binop Shl (Binop Shl (Verbatim "std::cout") (Arg "s")) (Verbatim "'\n'"))).
(** [get_line] reads into the result with [std::getline]. *)
#[export] Instance get_line_mapping : OperationMapping (Ref (@get_line)) :=
  effect_cpp ["iostream"] [] (Statements get_line_body).
(** [read] is [read_file_body]. *)
#[export] Instance read_mapping : OperationMapping (Ref (@read)) :=
  effect_cpp ["fstream"; "iostream"; "iterator"] ["path"] (Statements (read_file_body (Arg "path"))).
(** [write_file] is [write_file_body]. *)
#[export] Instance write_file_mapping : OperationMapping (Ref (@write_file)) :=
  effect_cpp ["fstream"] ["path"; "content"] (Statements (write_file_body (Arg "path") (Arg "content"))).
(** [append_file] is [append_file_body]. *)
#[export] Instance append_file_mapping : OperationMapping (Ref (@append_file)) :=
  effect_cpp ["fstream"] ["path"; "content"] (Statements (append_file_body (Arg "path") (Arg "content"))).
(** [file_exists] is [file_exists_body]. *)
#[export] Instance file_exists_mapping : OperationMapping (Ref (@file_exists)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"] (Statements (file_exists_body (Arg "path"))).
(** [remove_file] is [remove_file_body]. *)
#[export] Instance remove_file_mapping : OperationMapping (Ref (@remove_file)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"] (Statements (remove_file_body (Arg "path"))).
(** [try_get_line] is [try_get_line_body]. *)
#[export] Instance try_get_line_mapping : OperationMapping (Ref (@try_get_line)) :=
  effect_cpp ["iostream"; "string"; "utility"] [] (Statements (try_get_line_body "std")).
(** [try_read] is [try_read_body]. *)
#[export] Instance try_read_mapping : OperationMapping (Ref (@try_read)) :=
  effect_cpp ["cstddef"; "filesystem"; "fstream"; "string"; "system_error"; "utility"] ["path"]
    (Statements (try_read_body "std" (Arg "path"))).
(** [try_write_file] is [try_write_file_body]. *)
#[export] Instance try_write_file_mapping : OperationMapping (Ref (@try_write_file)) :=
  effect_cpp ["fstream"] ["path"; "content"] (Statements (try_write_file_body "std" (Arg "path") (Arg "content"))).
(** [try_append_file] is [try_append_file_body]. *)
#[export] Instance try_append_file_mapping : OperationMapping (Ref (@try_append_file)) :=
  effect_cpp ["fstream"] ["path"; "content"] (Statements (try_append_file_body "std" (Arg "path") (Arg "content"))).
(** [try_remove_file] is [try_remove_file_body]. *)
#[export] Instance try_remove_file_mapping : OperationMapping (Ref (@try_remove_file)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"] (Statements (try_remove_file_body (Arg "path"))).
