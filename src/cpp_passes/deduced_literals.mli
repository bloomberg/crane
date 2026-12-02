(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Literals and the types C++ gives them: a numeral's bare spelling, and
    string literals where C++ deduces the type.

    A Rocq string literal ([Literal (String _)]) is printed as the C++
    string literal, a character array, which converts to the mapped string
    type wherever that type is the one expected: a declared variable, a
    parameter, a declared return type.  Where C++ deduces the type from the
    expression instead -- a [return] in a lambda without a declared return
    type, an [auto] variable -- it would deduce [const char*]: the lambda's
    other returns of the string type then disagree with it, and a value
    converted from it again (a [crane::field] of the string) needs two user
    conversions.  There the literal is constructed as the mapped type's
    canonical object.  A literal taken as a read view is {!View_args}'s.

    A pass of {!Pipeline}, after {!View_args}. *)

(** The canonical object of the mapped string type holding [s], constructed
    from its characters (and their count, where they hold a NUL: an array
    read as a string stops at it); none where no mapping maps Rocq's
    primitive string. *)
val string_object : Pstring.t -> Cpp_ir.Lowered.Expr.t option

(** A literal with a bare spelling: its own type, and the literal spelled
    bare.  A numeral whose mapping offers one ({!Cpp_ir.Grammar.Numeral.t}),
    at its typed mapping's canonical type; an integer of a [<cstdint>] type
    whose value is an [int]; either as the whole of a structured mapping's
    body.  Spelled bare only where C++ converts it to its type
    ({!Contextual_spelling}). *)
val contextual : Cpp_ir.Lowered.Expr.t -> (Cpp_ir.Lowered.Type.t * Cpp_ir.Lowered.Expr.t) option

(** [e] spelled bare where it is a literal with a bare spelling. *)
val bare : Cpp_ir.Lowered.Expr.t -> Cpp_ir.Lowered.Expr.t

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
