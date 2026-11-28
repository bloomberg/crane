(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [Core.Quantifier]: the binder and body of a {!Core.Type.Forall}. *)

include Grammar.Quantifier

(** A quantifier of the frozen program ({!Phase.frozen}). *)
type frozen = Phase.frozen t
