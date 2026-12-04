(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An instance field holding an instance written inline is an instance of
    its own.

    A class whose field is itself a class ([unary_tostr :: ToStr unary])
    exposes that field as an associated type, and calls through it
    ([ops::unary_tostr::toStr(u)]) name a struct.  An instance giving the
    field by name ([unary_tostr := bool_tostr_inst]) has that struct already;
    one giving it inline ([unary_tostr := {| toStr := bool_tostr |}]) does
    not.  The inline record becomes a definition declared just before the
    instance, named after the instance and the field ([ops_unary_tostr]), and
    the field its name, so it is generated as any named instance is.

    Only for an instance that is a construction outright: under a lambda the
    inline record may read the instance's parameters, which a declaration
    of its own would have to take.

    Among the core passes, after {!Modutil}, which leaves the instance's body
    the construction its declaration builds. *)

(** The rewrite, over every module of a structure. *)
val structure : Core.Program.extracted -> Core.Program.extracted
