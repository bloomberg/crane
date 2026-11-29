(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

module Meta = struct
  type 'p cell = 'p Grammar.Meta.t = private {
    id : int;
    mutable contents : 'p Type.at option;
    scope : Names.Id.t list;
    phase : 'p Phase.is_extracted;
  }

  type t = Phase.extracted cell

  let fresh ~scope id = Grammar.Meta.make ~scope id None

  let fresh_like (type p) (m : p cell) ~scope id : p cell =
    match m.phase with
    | Phase.Extracted -> fresh ~scope id

  let cast (type p) (m : p cell) (t : Type.extracted) : p Type.at =
    match m.phase with
    | Phase.Extracted -> t
  let solved id t = Grammar.Meta.make ~scope:[] id (Some t)
  let frozen = ref false

  let solve m t =
    if !frozen && Sys.getenv_opt "CRANE_CHECK_IR" <> None then
      CErrors.anomaly Pp.(str "Crane: a metavariable of the frozen program was solved.");
    Grammar.Meta.set m t

  let freeze () = frozen := true
  let thaw () = frozen := false
  let is_frozen () = !frozen
end
