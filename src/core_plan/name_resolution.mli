(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** {1 Name Resolution}

    A per-extraction cache of how each inductive type is rendered.

    {!create} scans the [Core.Program.t] once, after
    {!Structure.analyze} and before rendering, and records for every
    inductive declared at top level or in a module structure its
    classification ({!Cpp_ir.Inductive.Kind}: sum, enum, record,
    eponymous record or type class) -- in a module structure, a functor's
    body or a module type's signature alike.  The printer reads the
    classification through {!Unit_plan.Cpp_names}; an inductive another
    unit or library declares is {!External}, the one case read from the
    tables.  Nothing here qualifies or renames a name.

    {2 Usage}

    {[
      let nrc = Name_resolution.create s in
      match Name_resolution.get_ind_kind nrc r with
      | Some kind -> (* the scan classified [r] *)
      | None -> (* not scanned: classify from the tables *)
    ]}

    {b Side-effect caveat.} Unlike a naive render-time resolver, {!create} must
    avoid [Base.Common.pp_global] / [Base.Common.pp_global_name], because those mutate
    [Base.Common]'s renaming tables; touching them at cache-creation time would emit
    premature renaming entries and change the output. This is why no name is
    pre-computed. *)

open Names

(** The cache: an inductive kind per scanned inductive. *)
type t

(** Create the cache for a structure. Called once per extraction pass, after
    {!Structure.analyze}.  A record is eponymous as [layout] says
    ({!Module_plan.is_eponymous_record}).
    @return a freshly built name resolution cache *)
val create : Module_plan.layout -> Core.Program.t -> t

(** Get the inductive classification for a type.
    @param t the name resolution cache
    @param r the inductive reference to look up
    @return [Some kind] if the classification has been registered, [None] otherwise *)
val get_ind_kind : t -> GlobRef.t -> Cpp_ir.Inductive.Kind.t option

(** How the unit's rendering classifies a reference: an inductive the unit
    declares, by its kind; any other reference -- one another unit or
    library declares -- [External], which the tables classify.  The scan
    covers every form of structure, so a unit's inductive is never
    [External]. *)
type answer =
  | Unit of Cpp_ir.Inductive.Kind.t
  | External

val classify : t -> GlobRef.t -> answer
