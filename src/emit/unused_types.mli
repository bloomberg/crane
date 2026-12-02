(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The type declarations a unit generates that nothing it writes names.

    Extraction collects every declaration the extracted ones depend on in
    Core, before erasure: a library's event family ([exceptE]), its error
    record ([Err]), the class an effect is parameterised by ([Refs]) are
    collected because a type mentions them, even where erasure leaves no
    trace of them in C++.  Written anyway, they cost the reader a definition
    and the includes it pulls.

    The rule: a type declaration (an inductive, a record, a type alias) at
    the top level of a library the unit does not extract -- [prunable], not
    the file being compiled nor a file holding what the extraction command
    names -- is written only if the finished program names it: one of its
    globals (the type, a constructor, a projection) is named by a finished
    declaration that is written, the declarations of types already found
    written included (a type named only in another type's field), or by
    what is written besides the program ([roots]: the eponymous record
    fields' types).  A type alias may be named by its name alone, which
    no global records -- by a promoted member, a member of a type, or the
    text of a mapping -- so one whose name any finished declaration holds
    there is written too.  An inductive named by another kernel name than any
    candidate's (the copy a module [Include]s) keeps every candidate of its
    name.  What the extracted modules and the file being compiled
    declare is the unit's API, which a hand-written driver may use, and is
    always written.  Decided once per unit, over the finished declarations
    of its program ({!Cpp_passes.Unit_program}), after erasure. *)

(** The entity a top-level item is generated as, where it is a type
    declaration a unit may leave unwritten: an inductive or a type alias. *)
val type_entity : _ Core.Module.Structure_item.at -> Base.Entity_id.t option

(** The top-level type declarations of [s] that [prunable] admits and the
    program [p] does not name, by entity. *)
val decide :
  prunable:(Names.ModPath.t -> bool) ->
  roots:Names.GlobRef.t list ->
  _ Core.Program.at ->
  Cpp_passes.Unit_program.t ->
  Base.Entity_id.Set.t

(** The type declarations of [s] that the structure [written] made of it
    ({!without}) does not hold. *)
val unused_in : written:'p Core.Program.at -> 'p Core.Program.at -> Base.Entity_id.Set.t

(** [s] without the top-level declarations of the entities [unused]. *)
val without : Base.Entity_id.Set.t -> 'p Core.Program.at -> 'p Core.Program.at

(** The structure analysis [a] without the type declarations of the
    entities [unused]: the modules the renders walk, and the enums written at
    global scope. *)
val analysis_without : Base.Entity_id.Set.t -> Core_plan.Structure.t -> Core_plan.Structure.t
