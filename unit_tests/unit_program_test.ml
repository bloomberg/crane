(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(* Entity identities, and the check that emission generates what the plan
   accounts for: {!Cpp_passes.Unit_program.helper} recognises a lifted helper and keys
   it by its {!Base.Lifted.t}; {!Cpp_passes.Unit_program.record} refuses to run while
   planning; {!Cpp_passes.Unit_program.check_against_plan} refuses an entity, or a
   helper lifted out of one, the unit does not declare; and
   {!Cpp_passes.Unit_program.record_lifted_ahead} accepts one helper handed on twice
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
      loop = None;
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
  let snapshot () =
    Cpp_passes.Unit_program.finish ~check_control:(fun ~unit:_ _ -> ()) Unit_plan.Context.detached []
  in
  let check_plan uses () = Cpp_passes.Unit_program.check_against_plan ~declares (snapshot ()) uses in
  let check_ahead uses () = Cpp_passes.Unit_program.check_against_ahead (snapshot ()) uses in
  let observe f = snd (Cpp_passes.Unit_program.observe_uses f) in
  Base.Common.end_planning ();
  let used_a = observe (fun () -> ignore (Cpp_passes.Unit_program.record (entity "a" [h]))) in
  Cpp_passes.Unit_program.record_lifted_ahead [helper_decl];
  check "emitting what the unit declares passes" (not (raises_anomaly (check_plan used_a)));
  check "the files took something generated ahead of nothing"
    (raises_anomaly (check_ahead used_a));
  Cpp_passes.Unit_program.record_ahead (entity "a" [h]);
  check "the files took what was generated ahead of them"
    (not (raises_anomaly (check_ahead used_a)));
  let used_b = observe (fun () -> ignore (Cpp_passes.Unit_program.record (entity "b" []))) in
  check "a second file's observations exclude the first file's"
    (raises_anomaly (check_ahead used_b) && not (raises_anomaly (check_ahead used_a)));
  let both = Cpp_passes.Unit_program.combine_uses used_a used_b in
  check "an entity the unit does not declare is refused" (raises_anomaly (check_plan both));
  Base.State.reset Base.State.Unit;
  let owned =
    Base.Lifted.make ~origin:(Some (r "stray")) ~binder:(Names.Id.of_string "go")
      (Let (Core.Occurrence.fresh ()))
  in
  let owned_decl = dfun (Base.Lifted.ref_of owned) [] in
  Cpp_passes.Unit_program.record_lifted_ahead [owned_decl];
  check "a helper lifted out of nothing the unit declares or emits is refused"
    (raises_anomaly (check_plan (observe (fun () -> ()))));
  Base.State.reset Base.State.Unit;
  let again = dfun (Base.Lifted.ref_of owned) [] in
  Cpp_passes.Unit_program.record_lifted_ahead [owned_decl; owned_decl];
  check "a helper handed on to another generation is one helper"
    (not (raises_user_error (fun () -> Cpp_passes.Unit_program.record_lifted_ahead [owned_decl])));
  check "a helper two generations lifted is refused"
    (raises_user_error (fun () -> Cpp_passes.Unit_program.record_lifted_ahead [again]))

let () =
  let module Program = Cpp_passes.Unit_program in
  let finish jobs = Program.finish ~check_control:(fun ~unit:_ _ -> ()) Unit_plan.Context.detached jobs in
  Base.State.reset Base.State.Unit;
  let name = Names.Id.of_string "run" in
  let declaration = {Program.owner = Source (Base.Entity_id.of_ref (r "run")); part = Declaration 0} in
  Program.record_entry_point {name; struct_ = None; runs_tree = false};
  let first = finish [Program.job declaration (dfun (r "run") [])] in
  Base.State.reset Base.State.Unit;
  let second = finish [] in
  check "lookup follows the supplied program even after reset"
    (Option.has_some (Program.find first declaration) && Program.find second declaration = None);
  check "the entry point belongs to the finished program"
    (Option.has_some (Program.entry_point first) && Program.entry_point second = None)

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
