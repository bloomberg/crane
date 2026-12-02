(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The spelling of the names Crane invents.

    C++ reserves to the implementation, in every scope, an identifier that
    begins with an underscore and an uppercase letter, or that holds two
    consecutive underscores.  So the template parameters Crane invents --
    conversion parameters, carrier aliases' element parameters -- are
    spelled [Crane<Role>] ([CraneU0]) while declarations are generated --
    once a declaration is final, its template parameters are renamed after
    their roles, clear of every name it writes ([U0];
    {!Cpp_passes.Template_names}) -- and the locals it derives from another
    name are joined to it without doubling an underscore.  A local keeps its
    leading underscore and lowercase letter, which only the global namespace
    reserves; the loop frames, types local to a function body, are spelled
    the same way ([_call], [_after_size_in_Node]).

    Every invented name of these kinds is spelled here, so the convention has
    one statement. *)

(** [s] with no two underscores side by side: the second of a pair is spelled
    [p] -- the prime that, in [acc''], became the pair in the first place.  The
    one rule every spelling here and every escaped source name obeys.  A name
    this changes may land on another one, which the caller resolves as for
    every other escaped name. *)
val separate_underscores : string -> string

(** [role r] is the name of the invented entity whose role is [r]: an
    identifier beginning with an uppercase letter, such as ["Enter"]. *)
val role : string -> string

(** {!role} as an identifier. *)
val id : string -> Names.Id.t

(** [indexed r i] is the [i]-th of a family of entities of role [r]
    ([CraneU0], [CraneU1]). *)
val indexed : string -> int -> Names.Id.t

(** [member r ~of_:n i] is the [i]-th of [n] entities of role [r]: {!id} when
    there is only one, {!indexed} otherwise ([CraneU], or [CraneU0] and
    [CraneU1]). *)
val member : string -> of_:int -> int -> Names.Id.t

(** [companion x r] is the generated companion of the member [x] in role [r]
    ([cons_crane_reuse], the reuse factory beside [cons]).  The [_crane_]
    infix marks it as generated; a source name would have to spell it out to
    collide. *)
val companion : Names.Id.t -> string -> Names.Id.t

(** Whether [y] is a {!companion} in role [r]. *)
val is_companion : string -> Names.Id.t -> bool

(** [joined a b] is [a] and [b] separated by one underscore, never two: a
    reserved [__] is not written where [a] ends or [b] starts with one. *)
val joined : string -> string -> string

(** [suffixed x s] is a local derived from [x] and marked by [s] ([l_value]
    for [l]), written in front of [x]'s trailing underscores ([l_value_] for
    [l_], the spelling of [l']), so it neither writes [__] nor meets the
    name derived from [x] without them. *)
val suffixed : Names.Id.t -> string -> Names.Id.t

(** [prefixed p x] is a local derived from [x] and marked by [p] (a prefix
    such as ["_next"], with no trailing underscore): [_next_x], or [_next_self]
    for [x = _self] rather than [_next__self]. *)
val prefixed : string -> Names.Id.t -> Names.Id.t

(** [cursor (Some x)] is the variable a loop keeps the current value of the
    parameter [x] in ([cur_x]); [cursor None] the one it keeps the current
    receiver in ([cur]), the receiver being [this], which no name spells. *)
val cursor : Names.Id.t option -> Names.Id.t

(** Whether [s] is a source name C++ takes as it is: ASCII letters, digits
    and underscores, starting with a letter, with no [__]. *)
val plain : string -> bool

(** [role_of x] is what follows the [Crane] of an invented name ({!role},
    {!indexed}): ["U0"] for [CraneU0]; [None] for any other name. *)
val role_of : Names.Id.t -> string option
