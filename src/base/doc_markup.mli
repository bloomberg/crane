(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Rocqdoc markup translated to Doxygen Markdown, and the [///] lines it is
    written as.

    - [[x]], a reference, is written as the caller resolves it
      ({!reference}): [@p x], or a code span holding the declaration's C++
      name or the text;
    - [[[ ... ]]] and [<< ... >>] on lines of their own are code blocks
      ([@code] ... [@endcode]), their lines kept as written;
    - [_emph_] is [*emph*];
    - [#html#] is its HTML; [%latex%] is dropped;
    - [* Heading] opening a line of a module's documentation is a heading
      ([##], one more [#] per star); lists ([- item]) are kept;
    - everything else is text, with the characters Doxygen would read as a
      command or a tag escaped.

    No line written can end the comment early: line endings are folded to
    [\n] and no line ends in a backslash ({!safe_line}). *)

(** What a bracketed reference names, as the documented declaration sees
    it. *)
type reference =
  | Parameter of string  (** one of its parameters, by its C++ name *)
  | Entity of string  (** a declaration of the unit, by its C++ name *)
  | Code  (** nothing known: written as code *)

(** [translate ~headings ~full_stops ~resolve text] is the rocqdoc [text] as
    Doxygen Markdown, one string per line, without the comment prefix.
    [resolve] is asked about the text of each [[...]] reference; [headings]
    reads a line opening with stars as a heading; [full_stops] ends a
    paragraph whose last sentence lacks one, and is not a list item, with a
    full stop. *)
val translate : ?headings:bool -> ?full_stops:bool -> resolve:(string -> reference) -> string -> string list

(** [escape text] is [text] with each character Doxygen reads as the start
    of a command, an entity, a tag or a code span (backslash, [@], [<],
    [>], [&], [#], [%], backtick) escaped by a backslash. *)
val escape : string -> string

(** Fold CRLF and a bare CR to LF.  A bare [\r] inside a [///] line ends
    the comment for the C++ compiler, which treats CR as a line break, while
    the byte is invisible in most editors: the text after it would be
    compiled as source (CWE-94/CWE-116). *)
val normalize_line_endings : string -> string

(** A line whose last character is a backslash is spliced with the next
    generated line: the standard deletes a backslash followed by a newline,
    and GCC and Clang also splice across trailing blanks, so trimming alone
    cannot neutralise it.  The spliced line would absorb the declaration
    that follows into the comment (CWE-94/CWE-116); a marker appended after
    the backslash keeps the line from ending in one. *)
val safe_line : string -> string

(** The tag a comment is printed under, invisible to every formatter the
    printer writes with, so that code reading a rendered declaration back
    can tell the comment from the declaration. *)
val tag : string

(** [comment ?indent lines] is [lines] as [///] comment lines, each
    prefixed with [indent] and followed by a newline; empty for no lines. *)
val comment : ?indent:string -> string list -> Pp.t

(** [trailing lines] is [lines] as [///<] comment lines documenting what
    precedes them, the first on that line: empty for no lines. *)
val trailing : string list -> Pp.t
