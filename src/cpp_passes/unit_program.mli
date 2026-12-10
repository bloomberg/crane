(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A unit's program: what it generated and what that finished as, one
    value keyed by one kind of id.  It sits at CppIR finishing: lowering
    (the Translation_* modules, driven by {!Emit.Entities}) fills it, the
    finishing passes ({!Pipeline}) turn its declarations into resolved
    CppIR, and the printer's renders read it.

    The walk ahead of the files generates every declaration the files write,
    and records each source declaration's generation as an {!entity}
    ({!record_ahead}), with the helpers lifted out of its bodies
    ({!record_lifted_ahead}); nothing records a helper as it is lifted.  An
    entity names the declarations its generation gives to finish by their
    {!id}.  {!Emit.Files.generate_ahead} then finishes all of them at once
    ({!finish}), each {!Pipeline.finish}ed once under its id, and
    returns the finished program by value.
    A file's render finds what it writes by id ({!find}): it takes the
    generation it writes from the walk ahead of the files, and numbers its
    declarations as the walk did.

    Each file's preparation returns the entities it takes ({!observe_uses}).
    {!check_against_ahead} holds the combined uses to the entities and declarations
    generated ahead, and {!check_against_plan} holds every unit to
    "emission generates what the unit declares, and the helpers lifted out
    of it".  Both run once a unit's files are rendered, before they are
    written ([Driver.Extract_env.print_structure_to_file]).

    It is a top-level module rather than a member of a [src/cpp_ir/]
    directory on purpose: a directory is one node of the dependency graph,
    and this module reaches the whole finishing pipeline ({!Pipeline},
    {!Erasure}), so as a member it would keep every pass from ever
    naming [Cpp_ir]. *)

(** {2 Ids} *)

(** Whose generation a declaration belongs to: a source declaration's, or a
    helper lifted out of one. *)
type owner =
  | Source of Base.Entity_id.t  (** a declaration of the unit's Core program *)
  | Generated of Base.Generated_entity_id.t  (** a helper lifted out of a body *)

(** Source entities before helpers, each kind by its own order. *)
val compare_owner : owner -> owner -> int

(** The owner's entity id, for diagnostics. *)
val pp_owner : owner -> Pp.t

(** Sets of owners, ordered by {!compare_owner}. *)
module Owner_set : Set.S with type elt = owner

(** Which of its owner's declarations a declaration is. *)
type part =
  | Declaration of int
      (** the [n]th declaration its owner's generation gives to finish *)
  | Methods
      (** the methods of the owner, an eponymous record, as the members of
          the struct they are merged into.  Each method is an entity of its
          own, and all of them name this one declaration: they are finished
          together, because they pass through every stage a member of the
          struct does. *)

(** The identity of a declaration of the program. *)
type id = {
  owner : owner;
  part : part;
}

(** The owner, then [#n] for its [n]th declaration or [#methods]. *)
val pp_id : id -> Pp.t

(** {2 Generations} *)

(** A helper lifted out of a body. *)
type helper = {
  helper_id : Base.Generated_entity_id.t;
      (** The helper's identity, made from its {!Base.Lifted.t}. *)
  helper_decl : Cpp_ir.Lowered.Decl.t;
      (** The declaration that defines it. *)
}

(** [helper d] is the helper [d] declares, if [d] is a lifted helper. *)
val helper : Cpp_ir.Lowered.Decl.t -> helper option

(** [helper_declaration h] is the id of [h]'s declaration: the only one of
    its own generation. *)
val helper_declaration : helper -> id

(** One source declaration's generation. *)
type entity = {
  entity_id : Base.Entity_id.t;
      (** The source declaration generated. *)
  declarations : id list;
      (** The declarations generating it gave to finish, in order: its own,
          or, for a method of an eponymous record, its record's
          {!Methods}. *)
  helpers : helper list;
      (** The helpers lifted out of its bodies that this generation claimed:
          a helper another entity lifted first in the same file is that
          entity's. *)
}

(** The globals [decls] name ({!Cpp_ir.Globrefs.iter}): what has to be
    declared before them. *)
val dependencies : Cpp_ir.Lowered.Decl.t list -> Base.Entity_id.Set.t

(** {2 The program} *)

(** A declaration to finish, under its id. *)
type job

(** [job id d] is [d], to finish as the declaration [id]. *)
val job : id -> Cpp_ir.Lowered.Decl.t -> job


(** A finished declaration of a program. *)
type declaration = {
  id : id;
  finished : Cpp_ir.Resolved.Decl.t;  (** In CppIR. *)
}

(** A unit's program. *)
type t

(** The source declarations' generations of a program, in the order they
    were recorded. *)
val entities : t -> entity list

(** The finished declarations of a program, in the order they were
    finished. *)
val declarations : t -> declaration list

(** The finished declarations of the given program, in finishing order. *)
val finished : t -> Cpp_ir.Resolved.Decl.t list

(** The promoted type variables its declarations write, in finishing order. *)
val promoted : t -> Names.Id.t list

(** The finished helpers of a program, in the order they were finished. *)
val helpers : t -> (Base.Generated_entity_id.t * Cpp_ir.Resolved.Decl.t) list

(** The headers the declarations of a program need for what they write down
    ({!Demands}). *)
val demands : t -> Base.Table.header list

(** The globals the declarations of a program write the names of
    ({!Demands.globals_of_decl}). *)
val globals : t -> Names.GlobRef.t list

(** {2 Building the unit's program}

    The unit's program is accumulated as the walk ahead of the files
    generates it. That accumulator is emptied with the other per-unit
    state. Finishing returns a snapshot as a value. *)

(** [record_ahead e] adds [e], and the helpers lifted out of it, to the
    unit's program as the walk ahead of the files generates it. *)
val record_ahead : entity -> unit

(** [record_lifted_ahead ds] adds the helpers among [ds], lifted by some
    generation of the walk ahead of the files, to the unit's program.  Under
    [CRANE_CHECK_IR] a helper is lifted by one generation: a second
    declaration of one already recorded is a violation, the same declaration
    handed on to another generation is not. *)
val record_lifted_ahead : Cpp_ir.Lowered.Decl.t list -> unit

(** [finish u jobs] is the program of the unit [u] with [jobs] finished,
    each once, in order: a job whose {!id} an earlier one finished already is that
    declaration.  What {!Demands} reads is read off the finished
    declaration.  Each struct's conversions between instantiations of its
    template (a [from_instantiation] constructor, an [is_conversion]
    method) are kept only where
    the finished program writes something a value may be converted at: the
    erased type, a conversion, a box, or a construction of a generated type
    at type arguments from one value.  Under
    [CRANE_CHECK_IR], two different declarations under one id are a
    violation. *)
val finish : check_control:Pipeline.control_check -> Unit_plan.Context.t -> job list -> t

(** [without u drop t] is [t] without the source entities [drop] admits:
    their generations, their declarations and the helpers lifted out of
    them, finished and not to be written; the headers, globals and promoted
    variables the rest write read off them again, and the conversions
    between instantiations dropped where what was taken out was all that
    could convert.  {!refinish} passes over
    a declaration taken out. *)
val without : Unit_plan.Context.t -> (Base.Entity_id.t -> bool) -> t -> t

(** Under [CRANE_CHECK_IR], fail unless [t] finished exactly the
    declarations its generations gave: those its entities name, and each
    lifted helper's. *)
val check_finished : t -> unit

(** A monadic [main] the unit's [.cpp] ends with an [int main()] wrapper
    around: the function [name] the wrapper calls, a member of the
    struct [struct_] if there is one, and whether what it returns is a
    reified tree the wrapper runs ([->run()]) rather than a monad erased to
    a plain call. *)
type entry_point = {
  name : Names.Id.t;
  struct_ : Names.Id.t option;
  runs_tree : bool;
}

(** [record_entry_point e]: generating the unit's [main] called for the
    wrapper [e]. *)
val record_entry_point : entry_point -> unit

(** The wrapper the unit's generations called for, if any. *)
val entry_point : t -> entry_point option

(** {2 Reading the finished program} *)

(** The declaration [id] of the given program, if it is there. *)
val find : t -> id -> Cpp_ir.Resolved.Decl.t option

(** {!find}, with the declaration's id. *)
val find_declaration : t -> id -> declaration option

(** [finishes_as u d f] is whether finishing [d], of the unit [u], again
    gives [f]. *)
val finishes_as :
  check_control:Pipeline.control_check -> Unit_plan.Context.t -> t -> Cpp_ir.Lowered.Decl.t -> Cpp_ir.Resolved.Decl.t -> bool

(** [refinish u jobs] finishes [jobs], of the unit [u], again, in order, and fails unless each
    comes out as it is in [program], under the same {!id}. *)
val refinish : check_control:Pipeline.control_check -> Unit_plan.Context.t -> t -> job list -> unit

(** {2 Checking what the files took} *)

(** Entities and declarations a file uses, recorded when checking IR. *)
type uses

val combine_uses : uses -> uses -> uses
val equal_uses : uses -> uses -> bool

(** Run a file's preparation and return its uses alongside its result. *)
val observe_uses : (unit -> 'a) -> 'a * uses

(** [record e] returns [e] and observes its use in the active file, if any.
    A declaration taken while planning is an error. *)
val record : entity -> entity

(** When checking ({!Base.Probe.checking}), an anomaly unless every entity
    generated ahead of the files or taken by them is one the unit
    [declares], and every helper was lifted out of an entity the unit
    declares or generated, or out of none: emission generates what was
    planned, and the helpers its bodies lift. *)
val check_against_plan : declares:(Names.GlobRef.t -> bool) -> t -> uses -> unit

(** When checking ({!Base.Probe.checking}), an anomaly unless the entities the
    two files took, with the helpers they claimed and the declarations they
    name, are exactly those generated ahead of them: the walk ahead
    generates what the renders write, and nothing else. *)
val check_against_ahead : t -> uses -> unit
