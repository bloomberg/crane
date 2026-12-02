(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A member of its own struct named bare in a member's definition.  See
    [own_members.mli]. *)

open Names

type decl = Cpp_ir.Lowered.Decl.t
type expr = Cpp_ir.Lowered.Expr.t

(* The struct a definition of [r] written outside every struct body is a
   member of, where [r] is a member of one by its own name: not a mapping,
   not lifted to namespace scope, not a member of an eponymous record, and
   not written through a collision wrapper other than that struct. *)
let own_struct (u : Unit_plan.Context.t) r =
  match r with
  | GlobRef.ConstRef _
    when (not (Base.Table.is_custom r))
         && (not (Core_plan.Module_plan.is_namespace_scope_ref u.modules r))
         && Option.is_empty (Core_plan.Module_plan.eponymous_record_containing u.modules r) -> (
    let base = Base.Common.pp_global_name Base.Common.Term r in
    match
      ( Core_plan.Scope_plan.of_declaration u.modules u.scopes r,
        Unit_plan.Cpp_names.wrapper_qualify u.modules r (Base.Cpp_name.unqualified base) )
    with
    | Some (s : Core_plan.Scope_plan.scope), Name {scopes; base = b}
      when String.equal b base
           && (scopes = [] || List.equal String.equal (List.map Base.Cpp_name.scope_text scopes) s.qualifier) ->
      Some s
    | _ -> None )
  | _ -> None

(* [body] with each global of the struct [scope] named by its own name where
   no name in [hidden] is its name. *)
let bare u scope hidden body =
  let rec fe (e : expr) : expr =
    match e with
    | Entity (r, tys, (None | Some {inline = None; _}))
      when (match own_struct u r with Some s -> Core_plan.Scope_plan.equal s scope | None -> false)
           && not (Id.Set.mem (Id.of_string (Base.Common.pp_global_name Base.Common.Term r)) hidden) ->
      Own_member (r, tys)
    | e -> Cpp_ir.Map.expr (rw ()) e
  and rw () = Cpp_ir.Map.make ~expr:fe ~stmt:(fun s -> Cpp_ir.Map.stmt (rw ()) s) ~type_:Fun.id () in
  List.map (Cpp_ir.Map.stmt (rw ())) body

let decl (u : Unit_plan.Context.t) (d : decl) : decl =
  let rec go tparams (d : decl) : decl =
    match d with
    | Template (tps, c, inner) -> Template (tps, c, go (List.map snd tps @ tparams) inner)
    | Namespace (w, ds) -> Namespace (w, List.map (go tparams) ds)
    | Function ({path = {outer = (r, _); inner = []}; shape = Definition (params, body); _} as f) -> (
      match (r, Core_plan.Scope_plan.of_declaration u.modules u.scopes r) with
      | GlobRef.ConstRef _, Some scope ->
        let hidden =
          Id.Set.of_list
            (tparams @ List.map fst params @ Cpp_ir.Variables.declared body @ Cpp_ir.Variables.free_in_body body)
        in
        Function {f with shape = Definition (params, bare u scope hidden body)}
      | _ -> d )
    | d -> d
  in
  go [] d
