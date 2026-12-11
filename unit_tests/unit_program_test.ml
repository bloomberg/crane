(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(* Entity identities, and the check that emission generates what the plan
   accounts for: {!Cpp_passes.Unit_program.helper} recognises a lifted helper and keys
   it by its {!Base.Lifted.t}; {!Cpp_passes.Unit_program.record} refuses to run while
   planning; {!Cpp_passes.Unit_program.check_against_plan} refuses an entity, or a
   helper lifted out of one, the unit does not declare; and
   {!Cpp_passes.Unit_program.generation} accepts one helper handed on twice
   but refuses two generations lifting the same helper. *)

open Crane_plugin

(* A function [r] returning nothing, of body [body]. *)
let dfun r body : Cpp_ir.Lowered.Decl.t =
  Function
    { path = {outer = (r, []); inner = []};
      return_type = Void;
      no_pure = false;
      constexpr = Undecided;
      shape = Definition ([], body);
      binders = [];
      modes = [];
      control = Control_ir.Outcome.Generated;
      after_declaration = false }

let check name cond =
  if not cond then (
    Printf.eprintf "unit_program: %s\n" name;
    exit 1 )

let r s = Names.GlobRef.VarRef (Names.Id.of_string s)

let raises_anomaly f =
  match f () with
  | () -> false
  | exception e -> CErrors.is_sync_anomaly e

let raises_user_error f =
  match f () with
  | () -> false
  | exception CErrors.UserError _ -> true

let () =
  Unix.putenv "CRANE_CHECK_IR" "1";
  let helper =
    Base.Lifted.make ~origin:None ~binder:(Names.Id.of_string "go") (Let (Core.Occurrence.fresh ()))
  in
  let helper_decl =
    dfun (Base.Lifted.ref_of helper) [Return (Some (Entity (r "callee", [], None)))]
  in
  let h =
    match Cpp_passes.Unit_program.helper helper_decl with
    | Some h -> h
    | None -> check "a lifted helper is recognised" false; assert false
  in
  check "a helper lifted outside any declaration has no owner"
    (Base.Generated_entity_id.owner h.helper_id = None);
  check "a helper is keyed by itself"
    (match Base.Generated_entity_id.role h.helper_id with Lifted_helper h -> Base.Lifted.equal h helper);
  check "an ordinary declaration is not a helper"
    (Cpp_passes.Unit_program.helper (dfun (r "f") [])
     = None);
  check "dependencies are the globals named"
    (Base.Entity_id.Set.mem (Base.Entity_id.of_ref (r "callee"))
       (Cpp_passes.Unit_program.dependencies [helper_decl]));
  let entity name helpers =
    { Cpp_passes.Unit_program.entity_id = Base.Entity_id.of_ref (r name); declarations = []; helpers }
  in
  check "nothing is generated while planning"
    (raises_anomaly (fun () -> ignore (Cpp_passes.Unit_program.record (entity "a" []))));
  let declares r' = List.exists (Names.GlobRef.UserOrd.equal r') [r "a"; r "owner"] in
  let snapshot ~entities ~helpers =
    let generation = Cpp_passes.Unit_program.generation ~entities ~helpers ~entry_point:None [] in
    Cpp_passes.Unit_program.finish ~check_control:(fun ~unit:_ _ -> ()) (Unit_plan.Context.detached ()) generation
  in
  let check_plan program uses () = Cpp_passes.Unit_program.check_against_plan ~declares program uses in
  let check_ahead program uses () = Cpp_passes.Unit_program.check_against_ahead program uses in
  let observe f = snd (Cpp_passes.Unit_program.observe_uses f) in
  Base.Common.end_planning ();
  let used_a = observe (fun () -> ignore (Cpp_passes.Unit_program.record (entity "a" [h]))) in
  let no_entities = snapshot ~entities:[] ~helpers:[helper_decl] in
  check "emitting what the unit declares passes" (not (raises_anomaly (check_plan no_entities used_a)));
  check "the files took something generated ahead of nothing"
    (raises_anomaly (check_ahead no_entities used_a));
  let planned_a = snapshot ~entities:[entity "a" [h]] ~helpers:[helper_decl] in
  check "the files took what was generated ahead of them"
    (not (raises_anomaly (check_ahead planned_a used_a)));
  let used_b = observe (fun () -> ignore (Cpp_passes.Unit_program.record (entity "b" []))) in
  check "a second file's observations exclude the first file's"
    (raises_anomaly (check_ahead planned_a used_b) && not (raises_anomaly (check_ahead planned_a used_a)));
  let both = Cpp_passes.Unit_program.combine_uses used_a used_b in
  check "an entity the unit does not declare is refused" (raises_anomaly (check_plan planned_a both));
  let owned =
    Base.Lifted.make ~origin:(Some (r "stray")) ~binder:(Names.Id.of_string "go")
      (Let (Core.Occurrence.fresh ()))
  in
  let owned_decl = dfun (Base.Lifted.ref_of owned) [] in
  let stray = snapshot ~entities:[] ~helpers:[owned_decl] in
  check "a helper lifted out of nothing the unit declares or emits is refused"
    (raises_anomaly (check_plan stray (observe (fun () -> ()))));
  let again = dfun (Base.Lifted.ref_of owned) [] in
  let package helpers () =
    ignore (Cpp_passes.Unit_program.generation ~entities:[] ~helpers ~entry_point:None [])
  in
  check "a helper handed on to another generation is one helper"
    (not (raises_user_error (package [owned_decl; owned_decl])));
  check "a helper two generations lifted is refused"
    (raises_user_error (package [owned_decl; again]))

let () =
  let module Program = Cpp_passes.Unit_program in
  let finish ~entry_point jobs =
    let generation = Program.generation ~entities:[] ~helpers:[] ~entry_point jobs in
    Program.finish ~check_control:(fun ~unit:_ _ -> ()) (Unit_plan.Context.detached ()) generation
  in
  Base.State.reset Base.State.Unit;
  let name = Names.Id.of_string "run" in
  let declaration = {Program.owner = Source (Base.Entity_id.of_ref (r "run")); part = Declaration 0} in
  let entry_point = Some {Program.name; struct_ = None; runs_tree = false} in
  let first = finish ~entry_point [Program.job declaration (dfun (r "run") [])] in
  let second = finish ~entry_point:None [] in
  check "lookup follows the supplied program after finishing another"
    (Option.has_some (Program.find first declaration) && Program.find second declaration = None);
  check "the entry point belongs to the finished program"
    (Program.entry_point first = entry_point && Program.entry_point second = None)

let () =
  let open Base.Table in
  let outer = Runtime "outer.h" and inner = Standard "inner" in
  with_header_observations @@ fun outer_headers ->
  written_needs_header outer;
  with_header_observations (fun inner_headers ->
    written_needs_header inner;
    check "a nested unit observes only its own header uses" (inner_headers () = [inner]);
    check "a missing requirement is reported"
      (raises_user_error (fun () -> check_written_headers ~required:[outer] ~observed:(inner_headers ()))));
  check "an outer unit keeps its observations after a nested unit" (outer_headers () = [outer]);
  check_written_headers ~required:[outer] ~observed:(outer_headers ())
