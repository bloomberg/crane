(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

type t =
  | Generated
  | Lowered of Loop.t
  | Kept of Loop.t
  | Declined of Loop.t * string
  | Failed of Loop.t * string

let loop = function Lowered l -> Some l | Generated | Kept _ | Declined _ | Failed _ -> None
