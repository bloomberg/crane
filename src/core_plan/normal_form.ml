(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

type t = Core_passes.Phase.normalizing

let passes lowering : Core_passes.Phase.normalizing Base.Pipeline_trace.pass list =
  let rewriting f (p : Core_passes.Phase.normalizing) = {p with structure = f p.structure} in
  Base.Pipeline_trace.
    [ pass "eta_expand" (fun (p : Core_passes.Phase.normalizing) ->
          {p with structure = Normalize.eta_expand ~types:p.types p.structure});
      pass "let_lambdas" (rewriting Normalize.let_lambdas);
      pass "spines" (rewriting Core_passes.Spines.structure);
      pass "normalize" (Normalize.structure lowering);
      effect_ "canonical" (fun (p : Core_passes.Phase.normalizing) -> Core_passes.Spines.check p.structure) ]

let pass_names =
  (* Naming the passes runs none of them, so nothing asks lowering. *)
  let unasked _ = assert false in
  Base.Pipeline_trace.names
    (passes
       { Normalize.app_result_type = (fun _ -> unasked);
         return_type_is_erased = (fun _ -> unasked);
         suspension = { Recursion.whole = (fun _ _ -> unasked); at_constructor = (fun ~self:_ ~binder_type:_ _ -> unasked) } })

let normalize lowering frozen =
  let schedule = Base.Pipeline_trace.run ~stage:"normalize" (passes lowering) in
  let p = schedule (Core_passes.Phase.normalizing frozen) in
  if Sys.getenv_opt "CRANE_CHECK_IR" <> None then Core_passes.Phase.check_normal_form ~replay:schedule p;
  p

let structure (p : t) = p.structure
let splices (p : t) = p.splices
let modules (p : t) = List.map (fun ((mp, _) as m) -> (mp, {p with structure = [m]})) p.structure
let recursion ~suspension groups p = Recursion.analyze ~suspension groups p

let opens (p : t) = p.opens
