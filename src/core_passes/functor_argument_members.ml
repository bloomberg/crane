(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A module passed to a functor has every member it declares, inline
    customs included.  See [functor_argument_members.mli]. *)

open Names

(* The paths a functor application anywhere in [struc] takes as an argument,
   and the alias each module defined as a path stands for. *)
let arguments_and_aliases (struc : Core.Program.extracted) =
  let args = ref [] and aliases = ref [] in
  let rec expr mp (me : Core.Module.Expr.extracted) =
    match me with
    | Core.Module.Expr.Path p -> Option.iter (fun mp -> aliases := (mp, p) :: !aliases) mp
    | Core.Module.Expr.Apply {functor_; argument} ->
      ( match argument with
      | Core.Module.Expr.Path p -> args := p :: !args
      | argument -> expr None argument );
      expr None functor_
    | Core.Module.Expr.Functor {body; _} -> expr None body
    | Core.Module.Expr.Structure {items; _} -> List.iter (item mp) items
  and item mp ((lbl, se) : Id.t * Core.Module.Structure_item.extracted) =
    match (se, mp) with
    | Core.Module.Structure_item.Module {Core.Module.expr = me; _}, Some mp -> expr (Some (MPdot (mp, lbl))) me
    | Core.Module.Structure_item.Module {Core.Module.expr = me; _}, None -> expr None me
    | _ -> ()
  in
  List.iter (fun (mp, l) -> List.iter (item (Some mp)) l) struc;
  (!args, !aliases)

(* The modules [args] name, each followed through the aliases it is
   defined as. *)
let passed_modules (struc : Core.Program.extracted) =
  let args, aliases = arguments_and_aliases struc in
  let rec close seen = function
    | [] -> seen
    | mp :: rest when ModPath.Set.mem mp seen -> close seen rest
    | mp :: rest ->
      let targets = List.filter_map (fun (a, p) -> if ModPath.equal a mp then Some p else None) aliases in
      close (ModPath.Set.add mp seen) (targets @ rest)
  in
  close ModPath.Set.empty args

(* The member forwarding to the inline custom [r], of type [type_]: a
   reference written at [r]'s name that no mapping knows, applying [r]. *)
let forwarder r (type_ : Core.Type.extracted) =
  match r with
  | GlobRef.ConstRef c ->
    let user = Constant.user c in
    let aside = KerName.make (MPdot (KerName.modpath user, Id.of_string "crane_forwarder")) (KerName.label user) in
    let r' = GlobRef.ConstRef (Constant.make user aside) in
    (* The custom applied, under a user name of its own: under the member's
       it would read as the member calling itself. *)
    let target = GlobRef.ConstRef (Constant.make aside (Constant.canonical c)) in
    Base.Table.add_type r' type_;
    let body = Base.Type_util.eta_expand_to type_ (Core.Expr.Global (Core.Global_use.monomorphic target)) in
    Some (Core.Decl.Value {entity = r'; body; type_})
  | _ -> None

(* Whether [type_] mentions no type variable: the forwarder applies [r] at
   no instantiation. *)
let rec monomorphic (type_ : Core.Type.extracted) =
  match type_ with
  | Core.Type.Variable _ | Core.Type.Variable_app _ | Core.Type.Meta _ | Core.Type.Hole _ -> false
  | Core.Type.Arrow {parameter; result} -> monomorphic parameter && monomorphic result
  | Core.Type.Global_app {type_arguments; _} -> List.for_all monomorphic type_arguments
  | _ -> true

let rec items passed path (l : (Id.t * Core.Module.Structure_item.extracted) list) =
  let here = ModPath.Set.mem path passed in
  let forwarded r type_ = if here && Base.Table.is_inline_custom r && monomorphic type_ then forwarder r type_ else None in
  List.concat_map
    (fun ((lbl, se) : Id.t * Core.Module.Structure_item.extracted) ->
      match se with
      | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; type_; _}) -> (
        match forwarded r type_ with
        | Some d -> [(lbl, Core.Module.Structure_item.Declaration d)]
        | None -> [(lbl, se)] )
      | Core.Module.Structure_item.Declaration (Core.Decl.Recursive_group fds) -> (
        (* A fixpoint whose every function is an inline custom is the
           functions' forwarders. *)
        let fds = Core.Nonempty.to_list fds in
        let ds =
          List.filter_map
            (fun ({entity = r; type_; _} : Core.Recursion.Definition.extracted) ->
              Option.map
                (fun d -> (Base.Common.label_of_r r, Core.Module.Structure_item.Declaration d))
                (forwarded r type_) )
            fds
        in
        if List.length ds = List.length fds then ds else [(lbl, se)] )
      | Core.Module.Structure_item.Module ({Core.Module.expr = Core.Module.Expr.Structure {path; items = l}; _} as m) ->
        let expr = Core.Module.Expr.Structure {path; items = items passed path l} in
        [(lbl, Core.Module.Structure_item.Module {m with Core.Module.expr})]
      | se -> [(lbl, se)] )
    l

let structure struc =
  let passed = passed_modules struc in
  if ModPath.Set.is_empty passed then struc else List.map (fun (mp, l) -> (mp, items passed mp l)) struc
