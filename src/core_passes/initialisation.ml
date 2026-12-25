(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names
module Set = Core.Ref.Can.Set
module Map = Core.Ref.Can.Map

type definition = {
  entity : GlobRef.t;
  file : ModPath.t;
  constant : bool;
  at_file_scope : bool;
  reads : GlobRef.t list;
}

(* Every definition of the program, with the files a functor is applied to
   or a module is an alias of: their members are named by another path than
   their own. *)
let definitions ~is_constant struc =
  let found = ref [] and renamed = ref ModPath.Set.empty in
  let declaration ~file ~at_file_scope d =
    let reads = ref [] in
    Modutil.decl_iter_references (fun r -> reads := r :: !reads) ignore ignore d;
    List.iter
      (fun (fd : Core.Recursion.Definition.t) ->
        found :=
          { entity = fd.entity;
            file;
            constant = is_constant fd.entity fd.type_;
            at_file_scope;
            reads = List.filter (fun r -> not (Core.Ref.Can.equal r fd.entity)) !reads }
          :: !found )
      (Base.Core_util.term_defs d)
  in
  let rec element ~file ~at_file_scope (_, se) =
    match (se : Core.Module.Structure_item.t) with
    | Declaration d -> declaration ~file ~at_file_scope d
    | Module m -> expression ~file m.expr
    | Module_type _ -> ()
  and expression ~file (e : Core.Module.Expr.t) =
    match e with
    | Path mp -> renamed := ModPath.Set.add mp !renamed
    | Functor {body; _} -> expression ~file body
    | Structure {items; _} -> List.iter (element ~file ~at_file_scope:false) items
    | Apply {functor_; argument} ->
      expression ~file functor_;
      expression ~file argument
  in
  List.iter (fun (file, items) -> List.iter (element ~file ~at_file_scope:true) items) struc;
  (List.rev !found, !renamed)

type t = {
  apart : Set.t;
  read_files : ModPath.Set.t option ModPath.Map.t;
}

(* Whether [r], which no definition of the program is recorded under, may be
   one all the same: a member of a functor's parameter, or of a module that
   is an alias or an application. *)
let may_be_renamed r =
  match r with
  | GlobRef.ConstRef c -> (
    match Constant.modpath c with MPfile _ -> false | MPdot _ | MPbound _ -> not (Base.Table.is_any_custom r) )
  | GlobRef.VarRef _ | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> false

let analyse ~is_constant struc =
  let defs, renamed = definitions ~is_constant struc in
  (* Read by the name it is defined under, and by no other. *)
  let named_exactly d = d.at_file_scope && not (ModPath.Set.mem d.file renamed) in
  let by_name = List.fold_left (fun m d -> Map.add d.entity d m) Map.empty defs in
  let rec reach seen r =
    if Set.mem r seen then seen
    else
      let seen = Set.add r seen in
      match Map.find_opt r by_name with Some d -> List.fold_left reach seen d.reads | None -> seen
  in
  let initialised = List.filter (fun d -> d.constant) defs in
  let reached =
    let roots = List.filter_map (fun d -> if named_exactly d then None else Some d.entity) defs in
    List.fold_left reach Set.empty (roots @ List.concat_map (fun d -> d.reads) initialised)
  in
  let apart =
    List.fold_left
      (fun s d -> if named_exactly d && not (Set.mem d.entity reached) then Set.add d.entity s else s)
      Set.empty initialised
  in
  let read_files file =
    let reads = List.concat_map (fun d -> if ModPath.equal d.file file then d.reads else []) initialised in
    let read = List.fold_left reach Set.empty reads in
    if Set.exists (fun r -> (not (Map.mem r by_name)) && may_be_renamed r) read then None
    else
      Some
        (Set.fold
           (fun r files ->
             match Map.find_opt r by_name with
             | Some d when d.constant && not (Set.mem r apart) -> ModPath.Set.add d.file files
             | _ -> files )
           read ModPath.Set.empty)
  in
  { apart;
    read_files = List.fold_left (fun m (file, _) -> ModPath.Map.add file (read_files file) m) ModPath.Map.empty struc }
