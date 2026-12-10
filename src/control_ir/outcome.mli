(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What control lowering made of a generated definition: the evidence a
    definition carries from lowering to the check over the finished program
    ([Control_to_cpp.Lower.check_lowered]), so the check reads the outcome
    off the declaration it checks and not off a registry kept beside it. *)

type t =
  | Generated
      (** no decision: control lowering never considered it, as it was
          generated *)
  | Lowered of Loop.t  (** the body is the machine of the loop *)
  | Kept of Loop.t
      (** left as generated where the plan commits to no loop of it here *)
  | Declined of Loop.t * string
      (** left as generated, for this reason, a supported decline read off
          the program's Core and its ControlIR before any C++ was lowered *)
  | Failed of Loop.t * string
      (** left as generated, for this reason, though the plan commits to a
          loop of it and nothing declined it: a build failure after
          commitment, which the check reports as a violation *)

(** The loop the body is, where it was lowered to one. *)
val loop : t -> Loop.t option
