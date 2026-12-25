(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What the initialisers of a separate extraction read.

    C++ leaves the order in which the variables of different translation
    units are initialised to the linker.  A constant another unit's
    initialiser reads, itself or through the functions it calls, has to be
    initialised by every unit including its header; one that only code run
    after initialisation reads can be defined in one unit and declared
    [extern] in the header. *)

type t = {
  apart : Core.Ref.Can.Set.t;
      (** The constants declared at the top of a file that the initialiser
          of no constant reads, directly or through what it names, at any
          depth. *)
  read_files : Names.ModPath.Set.t option Names.ModPath.Map.t;
      (** By file, the files declaring the constants, other than those
          [apart], its constants' initialisers read, at any depth: a unit
          running those initialisers has to initialise these first, and so
          to include their headers.  [None] where what they read is not
          known, a functor's parameter or application being named. *)
}

(** [analyse ~is_constant struc] reads the whole program [struc].
    [is_constant r t] says whether the definition [r] of type [t] is written
    as a variable.

    Conservative: a definition inside a module, whose members a functor
    application or an alias names by other paths, and every definition of a
    file a functor is applied to, are taken to be read by an initialiser. *)
val analyse : is_constant:(Names.GlobRef.t -> Core.Type.t -> bool) -> Core.Program.t -> t
