(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The rocqdoc comments of the declarations a unit emits, by identity.

    A library's comments are read from its sources: the [.glob] file Rocq
    writes beside its [.vo] says where each declaration's name is written
    (the data [rocq doc] links with), and the [.v] says which [(** ... *)]
    comment precedes that position.  A comment belongs to the declaration
    whose name follows it with nothing in between but keywords, attributes
    and a constructor bar ({!attaches}), unless it opens with a heading,
    which titles a section of the file instead.  Each library is read at most once
    per extraction, the first time one of its declarations is asked about.

    No comment is ever guessed: a library without a [.glob], or whose
    [.glob] was not written from the [.v] beside it, documents nothing. *)

(** {2 Source text} *)

(** A [(** ... *)] comment of a source file: its byte span, from its
    opening parenthesis to one past its closing one, and the text between
    the delimiters. *)
type comment = {
  start : int;
  stop : int;
  body : string;
}

(** The doc comments of a source text, in order.  Strings and nested
    comments are skipped as Rocq's lexer skips them; [(**)] and comments
    opening with three stars are not doc comments. *)
val comments : string -> comment list

(** [attaches text ~from ~at] is whether a comment ending at [from]
    documents the name written at [at]: between the two there is only
    whitespace, ordinary comments, attributes ([#[...]]), declaration
    keywords and constructor bars. *)
val attaches : string -> from:int -> at:int -> bool

(** {2 [.glob] definitions} *)

(** What a [.glob] definition line declares. *)
type kind =
  | Value  (** a constant, inductive, constructor, projection, class or instance *)
  | Module  (** a module or a module type *)

(** A definition line of a [.glob] file. *)
type definition = {
  kind : kind;
  position : int;  (** byte offset of the name in the [.v] *)
  name : Names.KerName.t;
}

(** [definitions glob] is the library a [.glob] file's text describes, the
    digest of the source it was written from ([None] for [DIGEST NO]), and
    its definition lines that name a declaration.  Binders, notations,
    section variables, sections and requires are not declarations. *)
val definitions : string -> (Names.DirPath.t * string option * definition list) option

(** {2 A library's comments} *)

(** The comments of one library, by kernel name. *)
type library

(** [library ~glob ~source] associates the comments of [source] with the
    definitions of [glob], two file texts: empty when the [.glob] does not
    describe the source its digest names ([source_digest] is the hex digest
    of [source]). *)
val library : glob:string -> source:string -> source_digest:string -> library

(** The comment of the value declaration named [kn] in a library. *)
val value_in : library -> Names.KerName.t -> string option

(** The comment of the module or module type named [kn] in a library. *)
val module_in : library -> Names.KerName.t -> string option

(** The comment that opens the library's file: its first doc comment, when
    only ordinary comments precede it and it documents no declaration. *)
val file_in : library -> string option

(** {2 Queries} *)

(** The comment of a global: a constant, inductive, constructor or
    projection.  Its user name is tried first, then the canonical name
    of the declaration it is a copy of. *)
val of_global : Names.GlobRef.t -> string option

(** The comment of a module or a module type. *)
val of_module : Names.ModPath.t -> string option

(** The comment opening the file of the library [dp]. *)
val of_library : Names.DirPath.t -> string option

(** [declared_before r ~before] is whether [r] is declared ahead of
    [before], as a name a comment on [before] can mean: in an earlier
    library, or earlier in the same one (by their [.glob] positions).
    [false] where the sources do not say. *)
val declared_before : Names.GlobRef.t -> before:Names.GlobRef.t -> bool
