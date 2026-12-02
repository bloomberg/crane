(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Whether an inductive is shaped like a list: exactly two constructors,
    one without fields and one holding an element and the inductive itself,
    in either order.  Its struct then declares a factory building a value
    from its elements ({!Base.Common.list_factory}), which a chain of its
    constructors written out in full is built by instead
    ({!Cpp_passes.List_literals}). *)

type t = {
  nil : Names.GlobRef.t;  (** the constructor without fields *)
  cons : Names.GlobRef.t;  (** the constructor holding an element and the rest *)
  tail_first : bool;  (** whether the rest is [cons]'s first field, the element its second *)
}

(** The shape of the generated inductive [r] (an inductive or one of its
    constructors), if it is list-shaped: not mapped to a custom type, not
    coinductive, and holding itself only at its own parameters. *)
val of_inductive : Names.GlobRef.t -> t option
