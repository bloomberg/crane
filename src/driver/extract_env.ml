(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open Constr
open Declarations
open Mod_declarations
open Names
open ModPath
open Libnames
open Pp
open CErrors
open Util
open Base.Table
open Rocq_to_core.Extraction
open Core_passes.Modutil
open Base.Common

(****************************************)
(** {1 Part I: computing Rocq environment} *)
(****************************************)

(** Returns the current toplevel environment as a (module_path, structure) pair
    with the structure reversed for bottom-up processing. *)
let toplevel_env () =
  let mp, struc = Safe_typing.flatten_env (Global.safe_env ()) in
  (mp, List.rev struc)

(** Returns all loaded library environments up to (and including) [dir_opt].
    If [dir_opt] is [None], includes the toplevel environment as well. *)
let environment_until dir_opt =
  let rec parse = function
    | [] when Option.is_empty dir_opt -> [toplevel_env ()]
    | [] -> []
    | d :: l ->
      let meb =
        Modops.destr_nofunctor
          (MPfile d)
          (mod_type (Global.lookup_module (MPfile d)))
      in
      ( match dir_opt with
      | Some d' when DirPath.equal d d' -> [(MPfile d, meb)]
      | _ -> (MPfile d, meb) :: parse l )
  in
  parse (Library.loaded_libraries ())

(** {2 Visit: a structure recording the needed dependencies for the current
    extraction} *)

module type VISIT = sig
  (* Reset the dependencies by emptying the visit lists *)
  val reset : unit -> unit

  (* Add the module_path and all its prefixes to the mp visit list. We'll keep
     all fields of these modules. *)
  val add_mp_all : ModPath.t -> unit

  (* Add reference / ... in the visit lists. These functions silently add the mp
     of their arg in the mp list *)
  val add_ref : GlobRef.t -> unit

  val add_kn : KerName.t -> unit

  val add_decl_deps : 'p Core.Decl.at -> unit

  val add_spec_deps : 'p Core.Signature.Declaration.at -> unit

  (* Test functions: is a particular object a needed dependency for the current
     extraction ? *)
  val needed_ind : MutInd.t -> bool

  val needed_cst : Constant.t -> bool

  val needed_mp : ModPath.t -> bool

  val needed_mp_all : ModPath.t -> bool
end

(** Visit module: dependency visitor that determines what to extract. Tracks
    which constants, inductives, and module paths are needed. *)
module Visit : VISIT = struct
  type must_visit = {
    mutable kn : KerName.Set.t;
    mutable mp : ModPath.Set.t;
    mutable mp_all : ModPath.Set.t;
  }

  (* the imperative internal visit lists *)
  let v = {kn = KerName.Set.empty; mp = ModPath.Set.empty; mp_all = ModPath.Set.empty}

  (* the accessor functions *)
  let reset () =
    v.kn <- KerName.Set.empty;
    v.mp <- ModPath.Set.empty;
    v.mp_all <- ModPath.Set.empty

  let needed_ind i = KerName.Set.mem (MutInd.user i) v.kn

  let needed_cst c = KerName.Set.mem (Constant.user c) v.kn

  let needed_mp mp = ModPath.Set.mem mp v.mp || ModPath.Set.mem mp v.mp_all

  let needed_mp_all mp = ModPath.Set.mem mp v.mp_all

  let add_mp mp =
    check_loaded_modfile mp;
    v.mp <- ModPath.Set.union (prefixes_mp mp) v.mp

  let add_mp_all mp =
    check_loaded_modfile mp;
    v.mp <- ModPath.Set.union (prefixes_mp mp) v.mp;
    v.mp_all <- ModPath.Set.add mp v.mp_all

  let add_kn kn =
    v.kn <- KerName.Set.add kn v.kn;
    add_mp (KerName.modpath kn)

  let add_ref =
    let open GlobRef in
    function
      | ConstRef c -> add_kn (Constant.user c)
      | IndRef (ind, _) | ConstructRef ((ind, _), _) -> add_kn (MutInd.user ind)
      | VarRef _ -> assert false

  (* Prune numeral-converter applications (e.g. [Nat.of_num_uint (...)]):
     Core writes them as the literals they compute ({!Core_passes.Numeral_literal.fold}),
     so the converter, its digit-chain argument, and everything they
     transitively reference are never emitted.  Visiting them anyway would
     pull in the vestigial [of_num_uint]/[of_uint]/[Uint] machinery that no
     generated code calls. *)
  let add_decl_deps d =
    decl_iter_references
      ~prune:Core_passes.Numeral_literal.converter_folds
      add_ref add_ref add_ref d;
    List.iter (fun r -> List.iter add_ref (type_instances r)) (Core_passes.Modutil.declared_refs d)

  let add_spec_deps s = spec_iter_references add_ref add_ref add_ref s
end

(** Computes which declarations are accessible from a module field. Adds
    constants, inductives, and submodules to the visit list. *)
let add_field_label mp = function
  | lab, (SFBconst _ | SFBmind _ | SFBrules _) ->
    Visit.add_kn (KerName.make mp lab)
  | lab, (SFBmodule _ | SFBmodtype _) -> Visit.add_mp_all (MPdot (mp, lab))

let rec add_labels mp = function
  | MoreFunctor (_, _, m) -> add_labels mp m
  | NoFunctor sign -> List.iter (add_field_label mp) sign

exception Impossible

(** Raises [Impossible] if the constant's type is an arity (type scheme). *)
let check_arity env cb =
  let t = cb.const_type in
  if Reduction.is_arity env t then raise Impossible

let get_body lbody = EConstr.of_constr lbody

(** Checks if a constant body is a (co)fixpoint at index [i]. A section
    can generalize a mutual fixpoint by wrapping it in shared lambdas. *)
let check_fix env sg cb i =
  match cb.const_body with
  | Def lbody ->
    let rec peel params body =
      match EConstr.kind sg body with
      | Lambda (name, ty, body) -> peel ((name, ty) :: params) body
      | Fix ((_, j), ((names, _, _) as recd))
        when Int.equal i j && (params = [] || Array.length names > 1) ->
        check_arity env cb;
        (true, params, recd)
      | CoFix (j, recd) when Int.equal i j && params = [] ->
        check_arity env cb;
        (false, params, recd)
      | _ -> raise Impossible
    in
    peel [] (get_body lbody)
  | Undef _ | OpaqueDef _ | Primitive _ | Symbol _ -> raise Impossible

(** Tests equality of two mutual fixpoint declarations (names, bodies,
    types). *)
let prec_declaration_equal sg (na1, ca1, ta1) (na2, ca2, ta2) =
  Array.equal
    (Context.eq_annot Name.equal (EConstr.ERelevance.equal sg))
    na1
    na2
  && Array.equal (EConstr.eq_constr sg) ca1 ca2
  && Array.equal (EConstr.eq_constr sg) ta1 ta2

(** Groups consecutive structure fields that form a mutual (co)fixpoint into
    a single definition with shared bodies and outer parameters. *)
let factor_fix env sg l cb msb =
  let is_fix, params, recd = check_fix env sg cb 0 in
  let n =
    Array.length
      (let fi, _, _ = recd in
       fi )
  in
  if Int.equal n 1 then
    ([|l|], is_fix, params, recd, msb)
  else (
    if List.length msb < n - 1 then raise Impossible;
    let msb', msb'' = List.chop (n - 1) msb in
    let labels = Array.make n l in
    List.iteri
      (fun j -> function
        | l, SFBconst cb' ->
          let is_fix', params', recd' = check_fix env sg cb' (j + 1) in
          if
            not
              ( is_fix = is_fix'
              && List.equal
                   (fun (name, ty) (name', ty') ->
                     Context.eq_annot (fun _ _ -> true) (EConstr.ERelevance.equal sg) name name'
                     && EConstr.eq_constr sg ty ty' )
                   params params'
              && prec_declaration_equal sg recd recd' )
          then
            raise Impossible;
          labels.(j + 1) <- l
        | _ -> raise Impossible )
      msb';
    (labels, is_fix, params, recd, msb'') )

(** Expanding a [module_alg_expr] into a version without abbreviations or
    functor applications. This is done via a detour to entries (hack proposed by
    Elie) *)

let vm_state =
  (* VM bytecode is not needed here *)
  let vm_handler _ _ _ () = ((), Vmemitcodes.BCuncompiled) in
  ((), {Mod_typing.vm_handler})

(** Expands a module algebraic expression into its structure and delta resolver
    by type-checking it. *)
let expand_mexpr env mp me =
  let inl = Declaremods.default_inline_level () in
  let state =
    ( (Environ.universes env, Univ.UnivConstraints.empty),
      Reductionops.inferred_universes )
  in
  let mb, (_, cst), _ =
    Mod_typing.translate_module state vm_state env mp inl (MExpr ([], me, None))
  in
  (mod_type mb, mod_delta mb)

(** Expands a module type algebraic expression into a full module type body. *)
let expand_modtype env mp me =
  let inl = Declaremods.default_inline_level () in
  let state =
    ( (Environ.universes env, Univ.UnivConstraints.empty),
      Reductionops.inferred_universes )
  in
  let mtb, _cst, _ =
    Mod_typing.translate_modtype state vm_state env mp inl ([], me)
  in
  mtb

let no_delta = Mod_subst.empty_delta_resolver

(** Flattens a module type into its structure and delta resolver, using a
    precomputed structure if available, otherwise expanding the algebraic
    expression. *)
let flatten_modtype env mp me_alg struc_opt =
  match struc_opt with
  | Some me -> (me, no_delta mp)
  | None ->
    let mtb = expand_modtype env mp me_alg in
    (mod_type mtb, mod_delta mtb)

(** Ad-hoc update of environment, inspired by [Mod_typing.check_with_aux_def].
*)

(** Builds a local environment for a [with Definition] clause by adding all
    structure fields before the targeted definition. *)
let env_for_mtb_with_def env mp me reso idl =
  let struc = Modops.destr_nofunctor mp me in
  let l = List.hd idl in
  let spot = function
    | l', SFBconst _ -> Id.equal l l'
    | _ -> false
  in
  let before = fst (List.split_when spot struc) in
  Environ.Internal.overwrite_structure mp before reso env

(** Resolves a label to a constant through a delta resolver. *)
let make_cst resolver mp l =
  Mod_subst.constant_of_delta_kn resolver (KerName.make mp l)

(** Resolves a label to a mutual inductive through a delta resolver. *)
let make_mind resolver mp l =
  Mod_subst.mind_of_delta_kn resolver (KerName.make mp l)

(* From a [structure_body] (i.e. a list of [structure_field_body]) to
   specifications. *)

let rec extract_structure_spec env mp reso = function
  | [] -> []
  | (l, SFBconst cb) :: msig ->
    let c = make_cst reso mp l in
    let s = extract_constant_spec env c cb in
    let specs = extract_structure_spec env mp reso msig in
    if logical_spec s then
      specs
    else (
      Visit.add_spec_deps s;
      (l, Core.Module.Signature_item.Declaration s) :: specs )
  | (l, SFBmind _) :: msig ->
    let mind = make_mind reso mp l in
    let s = Core.Signature.Declaration.Inductive {entity = mind; definition = extract_inductive env mind} in
    let specs = extract_structure_spec env mp reso msig in
    if logical_spec s then
      specs
    else (
      Visit.add_spec_deps s;
      (l, Core.Module.Signature_item.Declaration s) :: specs )
  | (l, SFBrules _) :: msig ->
    let specs = extract_structure_spec env mp reso msig in
    specs
  | (l, SFBmodule mb) :: msig ->
    let specs = extract_structure_spec env mp reso msig in
    let spec = extract_mbody_spec env (MPdot (mp, l)) mb in
    (l, Core.Module.Signature_item.Module spec) :: specs
  | (l, SFBmodtype mtb) :: msig ->
    let specs = extract_structure_spec env mp reso msig in
    let spec = extract_mbody_spec env (MPdot (mp, l)) mtb in
    (l, Core.Module.Signature_item.Module_type spec) :: specs

(* From [module_expression] to specifications *)

(* Invariant: the [me_alg] given to [extract_mexpr_spec] and
   [extract_mexpression_spec] should come from a [mod_type_alg] field. This way,
   any encountered [Core.Module.Expr.Path] should be a true module type. *)

and extract_mexpr_spec env mp1 (me_struct_o, me_alg) =
  match me_alg with
  | MEident mp ->
    Visit.add_mp_all mp;
    Core.Module.Type.Path mp
  | MEwith (me', WithDef (idl, (c, ctx))) ->
    let me_struct, delta = flatten_modtype env mp1 me' me_struct_o in
    let env' = env_for_mtb_with_def env mp1 me_struct delta idl in
    let mt = extract_mexpr_spec env mp1 (None, me') in
    let sg = Evd.from_env env in
    ( match extract_with_type env' sg (EConstr.of_constr c) with
    (* cb may contain some kn *)
    | None -> mt
    | Some (vl, typ) ->
      type_iter_references Visit.add_ref typ;
      Core.Module.Type.Refined {base = mt;
                                refinement = Core.Module.Refinement.Type_equation {path = idl;
                                                                                   parameters = vl;
                                                                                   definition = typ}} )
  | MEwith (me', WithMod (idl, mp)) ->
    Visit.add_mp_all mp;
    Core.Module.Type.Refined {base = extract_mexpr_spec env mp1 (None, me');
                              refinement = Core.Module.Refinement.Module_equation {path = idl; definition = mp}}
  | MEapply _ ->
    (* No higher-order module type in OCaml : we use the expanded version *)
    let me_struct, delta = flatten_modtype env mp1 me_alg me_struct_o in
    extract_msignature_spec env mp1 delta me_struct

and extract_mexpression_spec env mp1 (me_struct, me_alg) =
  match me_alg with
  | MEMoreFunctor me_alg' ->
    let mbid, mtb, me_struct' =
      match me_struct with
      | MoreFunctor (mbid, mtb, me') -> (mbid, mtb, me')
      | _ -> assert false
    in
    let mp = MPbound mbid in
    let env' = Environ.Internal.overwrite_module_parameter mbid mtb env in
    Core.Module.Type.Functor {parameter = mbid;
                              parameter_type = extract_mbody_spec env mp mtb;
                              result = extract_mexpression_spec env' mp1 (me_struct', me_alg')}
  | MENoFunctor m -> extract_mexpr_spec env mp1 (Some me_struct, m)

and extract_msignature_spec env mp1 reso = function
  | NoFunctor struc ->
    let env' = Environ.Internal.overwrite_structure mp1 struc reso env in
    Core.Module.Type.Signature {path = mp1; items = extract_structure_spec env' mp1 reso struc}
  | MoreFunctor (mbid, mtb, me) ->
    let mp = MPbound mbid in
    let env' = Environ.Internal.overwrite_module_parameter mbid mtb env in
    Core.Module.Type.Functor {parameter = mbid;
                              parameter_type = extract_mbody_spec env mp mtb;
                              result = extract_msignature_spec env' mp1 reso me}

and extract_mbody_spec : 'a. _ -> _ -> 'a generic_module_body -> _ =
 fun env mp mb ->
   match mod_type_alg mb with
   | Some ty -> extract_mexpression_spec env mp (mod_type mb, ty)
   | None ->
     (* Fall back to expanding the signature *)
     extract_msignature_spec env mp (mod_delta mb) (mod_type mb)

(** Recursively extracts a module structure to Core declarations. When all=false,
    only extracts needed declarations based on dependency analysis. Evaluation
    order (last to first) ensures correct dependencies. *)
let rec extract_structure access env mp reso ~all = function
  | [] -> []
  | (l, SFBconst cb) :: struc when Base.Mapping_discovery.is_mapping_instance_type cb.const_type ->
    extract_structure access env mp reso ~all struc
  | (l, SFBconst cb) :: struc ->
    ( try
        let sg = Evd.from_env env in
        (* An instance of a singleton class is extracted as an instance,
           whatever its body: the fixpoint is its method's. *)
        if singleton_instance_class ~env (GlobRef.ConstRef (make_cst reso mp l)) <> None then
          raise Impossible;
        let vl, is_fix, params, recd, struc = factor_fix env sg l cb struc in
        let vc = Array.map (make_cst reso mp) vl in
        let ms = extract_structure access env mp reso ~all struc in
        let b = Array.exists Visit.needed_cst vc in
        if all || b then
          let d = extract_fixpoint env sg vc is_fix params recd in
          if (not b) && logical_decl d then
            ms
          else (
            (* Skip dependency tracking for fixpoints whose bodies are
               entirely replaced by inline-custom C++ code. *)
            if not (Array.for_all
                      (fun c -> is_inline_custom (GlobRef.ConstRef c)) vc) then
              Visit.add_decl_deps d;
            (l, Core.Module.Structure_item.Declaration d) :: ms )
        else
          ms
      with Impossible ->
        let ms = extract_structure access env mp reso ~all struc in
        let c = make_cst reso mp l in
        let b = Visit.needed_cst c in
        if all || b then
          let d = extract_constant access env c cb in
          if (not b) && logical_decl d then
            ms
          else (
            (* Skip dependency tracking for constants whose bodies are
               replaced by inline-custom C++ code. *)
            if not (is_inline_custom (GlobRef.ConstRef c)) then
              Visit.add_decl_deps d;
            (l, Core.Module.Structure_item.Declaration d) :: ms )
        else
          ms )
  | (l, SFBmind mib) :: struc ->
    let ms = extract_structure access env mp reso ~all struc in
    let mind = make_mind reso mp l in
    let b = Visit.needed_ind mind in
    if all || b then
      let d = Core.Decl.Inductive {entity = mind; definition = extract_inductive env mind} in
      (* An all-[Prop] inductive has no C++ meaning: nothing that reaches it
         spells it, because every position it could occupy erases.  Drop it
         even when something asked for it -- a [Prop] type reached through a
         type argument marks it needed, and emitting it then puts an enum in
         the header that no declaration refers to. *)
      if logical_decl d then
        ms
      else (
        (* Skip dependency tracking for inductives with a custom
           C++ extraction — their Rocq definitions are not emitted. *)
        if not (is_custom (GlobRef.IndRef (mind, 0))) then
          Visit.add_decl_deps d;
        (l, Core.Module.Structure_item.Declaration d) :: ms )
    else
      ms
  | (l, SFBrules rrb) :: struc ->
    let b =
      List.exists (fun (cst, _) -> Visit.needed_cst cst) rrb.rewrules_rules
    in
    let ms = extract_structure access env mp reso ~all struc in
    if all || b then (
      List.iter
        (fun (cst, _) -> Base.Table.add_symbol_rule (ConstRef cst) l)
        rrb.rewrules_rules;
      ms )
    else
      ms
  | (l, SFBmodule mb) :: struc ->
    let ms = extract_structure access env mp reso ~all struc in
    let mp = MPdot (mp, l) in
    (* Skip module if it's in the skip module set *)
    if is_skip_module mp then
      ms
    else
      let all' = all || Visit.needed_mp_all mp in
      if all' || Visit.needed_mp mp then
        (l, Core.Module.Structure_item.Module (extract_module access env mp ~all:all' mb)) :: ms
      else
        ms
  | (l, SFBmodtype mtb) :: struc ->
    let ms = extract_structure access env mp reso ~all struc in
    let mp = MPdot (mp, l) in
    (* Skip module type if it's in the skip module set *)
    if is_skip_module mp then
      ms
    else if all || Visit.needed_mp mp then
      (l, Core.Module.Structure_item.Module_type (extract_mbody_spec env mp mtb)) :: ms
    else
      ms

(** Extracts a module expression (functor application, module identifier, etc.).
    Handles Core.Module.Expr.Path, Core.Module.Expr.Apply, and expands module expressions as needed. *)
and extract_mexpr access env mp = function
  | MEwith _ -> assert false (* no 'with' syntax for modules *)
  | me when lang () != Cpp ->
    (* In Haskell/Scheme, we expand everything. For now, we also extract
       everything, dead code will be removed later (see
       [Core_passes.Modutil.optimize_struct]. *)
    let sign, delta = expand_mexpr env mp me in
    extract_msignature access env mp delta ~all:true sign
  | MEident mp ->
    if is_modfile mp && not (modular ()) then error_MPfile_as_mod mp false;
    Visit.add_mp_all mp;
    Core.Module.Expr.Path mp
  | MEapply (me, arg) ->
    Core.Module.Expr.Apply {functor_ = extract_mexpr access env mp me;
                            argument = extract_mexpr access env mp (MEident arg)}

(** Extracts a module expression with functor support. Handles both MENoFunctor
    (simple module) and MEMoreFunctor (functor) cases. *)
and extract_mexpression access env mp mty = function
  | MENoFunctor me -> extract_mexpr access env mp me
  | MEMoreFunctor me ->
    let mbid, mtb, mty =
      match mty with
      | MoreFunctor (mbid, mtb, mty) -> (mbid, mtb, mty)
      | NoFunctor _ -> assert false
    in
    let mp1 = MPbound mbid in
    let env' = Environ.Internal.overwrite_module_parameter mbid mtb env in
    Core.Module.Expr.Functor {parameter = mbid;
                              parameter_type = extract_mbody_spec env mp1 mtb;
                              body = extract_mexpression access env' mp mty me}

and extract_msignature access env mp reso ~all = function
  | NoFunctor struc ->
    let env' = Environ.Internal.overwrite_structure mp struc reso env in
    Core.Module.Expr.Structure {path = mp; items = extract_structure access env' mp reso ~all struc}
  | MoreFunctor (mbid, mtb, me) ->
    let mp1 = MPbound mbid in
    let env' = Environ.Internal.overwrite_module_parameter mbid mtb env in
    Core.Module.Expr.Functor {parameter = mbid;
                              parameter_type = extract_mbody_spec env mp1 mtb;
                              body = extract_msignature access env' mp reso ~all me}

(** Builds the Core module structure for a given module body. Extracts both the
    implementation and type signature. *)
and extract_module access env mp ~all mb =
  (* A module has an empty [mod_expr] when : - it is a module variable (for
     instance X inside a Module F [X:SIG]) - it is a module assumption (Declare
     Module). Since we look at modules from outside, we shouldn't have
     variables. But a Declare Module at toplevel seems legal (cf #2525). For the
     moment we don't support this situation. *)
  let impl =
    match mod_expr mb with
    | Abstract -> error_no_module_expr mp
    | Algebraic me -> extract_mexpression access env mp (mod_type mb) me
    | Struct (reso, sign) ->
      (* This module has a signature, otherwise it would be FullStruct. We
         extract just the elements required by this signature. *)
      let () = add_labels mp (mod_type mb) in
      let sign = Modops.annotate_struct_body sign (mod_type mb) in
      extract_msignature access env mp reso ~all:false sign
    | FullStruct ->
      extract_msignature access env mp (mod_delta mb) ~all (mod_type mb)
  in
  (* Slight optimization: for modules without explicit signatures ([FullStruct]
     case), we build the type out of the extracted implementation *)
  let typ =
    match mod_expr mb with
    | FullStruct ->
      assert (Option.is_empty (mod_type_alg mb));
      mtyp_of_mexpr impl
    | Algebraic fae when Option.is_empty (mod_type_alg mb) ->
      (* For module applications without explicit type, try to infer from
         functor *)
      let inferred_alg_type =
        match fae with
        | MENoFunctor me ->
          ( match me with
          | MEapply (func, _) ->
            (* Handle both simple (Core.Module.Expr.Path) and nested (Core.Module.Expr.Apply) functor
               applications *)
            let rec get_base_functor = function
              | MEident mp -> Some mp
              | MEapply (f, _) -> get_base_functor f
              | _ -> None
            in
            ( match get_base_functor func with
            | Some func_mp ->
              ( try
                  let func_mb = Global.lookup_module func_mp in
                  (* Extract the return type from the functor signature *)
                  let rec get_functor_return_type = function
                    | MEMoreFunctor fae -> get_functor_return_type fae
                    | MENoFunctor me ->
                      (* For MEwith, extract just the base module type *)
                      let rec extract_base_from_with = function
                        | MEwith (me', _) -> extract_base_from_with me'
                        | base -> base
                      in
                      Some (MENoFunctor (extract_base_from_with me))
                  in
                  match mod_type_alg func_mb with
                  | Some alg -> get_functor_return_type alg
                  | None -> None
                with _ -> None )
            | None -> None )
          | _ -> None )
        | MEMoreFunctor _ -> None
      in
      ( match inferred_alg_type with
      | Some alg_ty -> extract_mexpression_spec env mp (mod_type mb, alg_ty)
      | None -> extract_mbody_spec env mp mb )
    | _ -> extract_mbody_spec env mp mb
  in
  {Core.Module.expr = impl; type_ = typ}

(** Extracts a monomorphic environment for the given references and module
    paths. Computes which declarations are needed and builds Core structures. *)
let mono_environment ~opaque_access refs mpl =
  Visit.reset ();
  List.iter Visit.add_ref refs;
  List.iter Visit.add_mp_all mpl;
  let env = Global.env () in
  let l = List.rev (environment_until None) in
  List.rev_map
    (fun (mp, struc) ->
      ( mp,
        extract_structure
          opaque_access
          env
          mp
          (no_delta mp)
          ~all:(Visit.needed_mp_all mp)
          struc ) )
    l

(**************************************)
(** {1 Part II : Input/Output primitives} *)
(**************************************)

(** Returns the language descriptor for the current extraction target. *)
let descr () =
  match lang () with
  | Cpp -> Emit.Files.cpp_descr

(* From a filename string "foo.cpp" or "foo", builds "foo.cpp" and "foo.h" Works
   similarly for the other languages. *)

let default_id = Id.of_string "Main"

(** BDE-flavored standard headers using [bsl_*] naming. *)
let header_imports_bsl =
  [
    "bsl_concepts.h";
    "bsl_functional.h";
    "bsl_iostream.h";
    "bsl_memory.h";
    "bsl_stdexcept.h";
    "bsl_string.h";
    "bsl_type_traits.h";
    "bsl_variant.h";
    "bsl_vector.h";
  ]

(** The standard headers whose names Crane writes in [bsl::] under BDE, and
    so includes as [bsl_<h>.h]. *)
let bsl_flavoured =
  ["concepts"; "functional"; "iostream"; "memory"; "optional"; "stdexcept"; "string"; "type_traits"; "variant"; "vector"]

(** The header a BDE build includes for the demanded standard header [h]:
    [bsl_<h>.h] for a name written in [bsl::], and [h] itself for one written
    in [std::] ([std::any], [std::atomic], [std::forward], ...). *)
let bde_standard_header h = if List.mem h bsl_flavoured then "bsl_" ^ h ^ ".h" else h

let mk_include s = str ("#include <" ^ s ^ ">")
let mk_include_quoted s = str ("#include \"" ^ s ^ "\"")

(** True when BDE (Bloomberg Development Environment) mode is active. *)
let is_bde () = String.equal (Base.Table.std_lib ()) "BDE"

(** Generates the [#include] block for a C++ implementation file: the
    component's own header, then [own], the standard and mapped headers
    only the implementation asks for.  In BDE mode every one is included
    again. *)
let header ?(own = []) fn () =
  (* The producing binary, named by the artifact itself under [CRANE_STAMP]:
     see {!Base.Table.stamp_build}.  The implementation file is stamped as well as
     the header because both are compared, and a witness on one of two files
     leaves the other saying nothing. *)
  let build_stamp =
    if Base.Table.stamp_build () then
      str ("// crane-plugin " ^ Base.Table.plugin_build_stamp ()) ++ fnl ()
    else mt ()
  in
  (* Component's own header must be first include (BDE Rule 5.5) *)
  let self_include =
    build_stamp
    ++
    match fn with
    | Some s ->
      let s = Filename.basename s in
      let hdr = Filename.remove_extension s ^ ".h" in
      mk_include_quoted hdr ++ fnl ()
    | None -> mt ()
  in
  if is_bde () then
    let imps = get_custom_imports () in
    let h =
      List.fold_left
        (fun p s -> p ++ mk_include s ++ fnl ())
        (str "")
        (CList.uniquize (header_imports_bsl @ imps))
    in
    self_include
    ++ fnl ()
    ++ h
    ++ fnl2 ()
    ++ str "namespace BloombergLP {"
    ++ fnl2 ()
    ++ str "}"
  else
    self_include ++ prlist (fun h -> mk_include h ++ fnl ()) own ++ fnl2 ()

(** Runtime policies must be set before any include, including an import
    from a mapping that pulls in a runtime header indirectly. *)
let runtime_defines (config : Base.Table.unit_config) =
  List.filter_map
    (fun (enabled, name) -> if enabled then Some ("#define " ^ name ^ " 1") else None)
    [ (Base.Table.arena_enabled (), "CRANE_ARENA");
      (config.non_atomic_rc, "CRANE_NON_ATOMIC_RC");
      (config.single_threaded, "CRANE_SINGLE_THREADED") ]

(** Generates the header file preamble: [#pragma once], includes, and BDE
    concept boilerplate (if applicable). *)
let spec_header ?(unit_includes = []) ?(file_doc = mt ()) ~(config : Base.Table.unit_config) ~headers ~imports si () =
  (* Headers of the units that already emitted libraries this one depends on
     come first: they are the reason those declarations are absent below. *)
  let imps = List.map (fun u -> u ^ ".h") unit_includes @ imports in
  let standard_headers = List.filter_map (function Base.Table.Standard h -> Some h | Runtime _ -> None) headers in
  let himports =
    if is_bde () then header_imports_bsl @ List.map bde_standard_header standard_headers
    else standard_headers
  in
  (* A standard header the code demands may be a mapping's import too: each
     is included once, where it first comes. *)
  let included = CList.uniquize (himports @ imps) in
  (* The producing binary, named by the artifact itself under [CRANE_STAMP]:
     see {!Base.Table.stamp_build}.  Ahead of [#pragma once], and a comment so
     nothing downstream reads it. *)
  let build_stamp =
    if Base.Table.stamp_build () then
      str ("// crane-plugin " ^ Base.Table.plugin_build_stamp ()) ++ fnl ()
    else mt ()
  in
  (* A header file is included once: the preamble printed to the response
     window, with no file, has nothing to protect. *)
  let pragma_once =
    build_stamp
    ++
    match si with
    | Some _ -> str "#pragma once" ++ fnl () ++ file_doc ++ fnl ()
    | None -> mt ()
  in
  let h = prlist (fun define -> str define ++ fnl ()) (runtime_defines config) in
  let h =
    List.fold_left
      (fun p s -> p ++ mk_include s ++ fnl ())
      h
      included
  in
  (* The runtime headers the code demands, each once: not one a mapping's
     import already writes, nor one another of them includes
     ({!Cpp_ir.Crane_rt.includes_header}).  [crane::immortal], for a
     function's constants, is shared_block.h's ({!Cpp_passes.Constants});
     [crane::erase_fn], for function values stored into erased fields,
     crane_fn.h's, so that separate extraction does not write the template
     into every header; [crane::rc] (selected by [Crane NonAtomicRc]) is
     rc.h's, and [crane::counting_ptr] (selected by [CRANE_COUNT_RC])
     count_rc.h's. *)
  let runtime =
    let demanded name = List.mem (Base.Table.Runtime name) headers in
    let needs header = List.mem header headers in
    List.filter_map
      (fun (wanted, header) -> if wanted && not (List.mem header included) then Some header else None)
      [ (demanded Cpp_ir.Crane_rt.fn_header, Cpp_ir.Crane_rt.fn_header);
        (demanded Cpp_ir.Crane_rt.variant_header, Cpp_ir.Crane_rt.variant_header);
        (demanded Cpp_ir.Crane_rt.shared_variant_header, Cpp_ir.Crane_rt.shared_variant_header);
        (demanded Cpp_ir.Crane_rt.shared_block_header, Cpp_ir.Crane_rt.shared_block_header);
        (demanded Cpp_ir.Crane_rt.field_header, Cpp_ir.Crane_rt.field_header);
        (demanded Cpp_ir.Crane_rt.obj_header, Cpp_ir.Crane_rt.obj_header);
        (demanded Cpp_ir.Crane_rt.saturating_header, Cpp_ir.Crane_rt.saturating_header);
        (Base.Table.has_any_coinductive (), Cpp_ir.Crane_rt.lazy_header);
        (needs Base.Table.itree_header, Cpp_ir.Crane_rt.itree_header);
        (needs Base.Table.erase_fn_header, Cpp_ir.Crane_rt.erasure_header);
        (needs Base.Table.arena_header, "arena.h");
        (config.non_atomic_rc, "rc.h");
        (config.count_rc, "count_rc.h");
        (needs Base.Table.small_vector_header, "small_vector.h") ]
  in
  let h =
    List.fold_left
      (fun h header ->
        if List.exists (fun other -> Cpp_ir.Crane_rt.includes_header other header) (runtime @ included) then h
        else h ++ mk_include_quoted header ++ fnl ())
      h runtime
  in
  (* A unit that runs on several threads (it starts them, or uses
     transactional memory, as its configuration says) needs atomic counts
     in every shared runtime block it can reach, and within one translation
     unit the policy is fixed by whichever runtime header came first --
     possibly another unit's, under [Crane NonAtomicRc].  That is checked
     here, after every include, so it is a compile error rather than a
     race. *)
  let h =
    if config.concurrent then
      h
      ++ mk_include_quoted "shared_block.h"
      ++ fnl ()
      ++ str
           "static_assert(crane::rc_is_atomic, \"this unit runs on several \
            threads, but a header included before it chose \
            CRANE_NON_ATOMIC_RC\");"
      ++ fnl ()
    else
      h
  in
  let fun_concept =
    if is_bde () then
      "template <class From, class To>\n\
       concept convertible_to = bsl::is_convertible<From, To>::value;\n\n\
       template <class T, class U>\n\
       concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, \
       T>::value;"
    else
      ""
  in
  if is_bde () then
    pragma_once
    ++ h
    ++ fnl2 ()
    ++ str "using namespace BloombergLP;"
    ++ fnl ()
    ++ str fun_concept
    ++ fnl2 ()
  else
    pragma_once
    ++ h
    ++ fnl2 ()
    ++ str fun_concept
    ++ fnl2 ()

(** Computes the (impl_file, header_file, module_id) triple for monolithic
    extraction from an optional filename. *)
let mono_filename f =
  let d = descr () in
  match f with
  | None -> (None, None, default_id)
  | Some f ->
    let f =
      if Filename.check_suffix f d.file_suffix then
        Filename.chop_suffix f d.file_suffix
      else
        f
    in
    let id = default_id in
    let f =
      if Filename.is_relative f then
        Filename.concat (output_directory_for_module ()) f
      else
        f
    in
    (Some (f ^ d.file_suffix), Option.map (( ^ ) f) d.sig_suffix, id)

(** Builds (impl_file, header_file, module_id) for a module file path in
    separate extraction mode. *)
let module_filename mp =
  let f = file_of_modfile mp in
  let id = Id.of_string f in
  let f = Filename.concat (output_directory_for_module ()) f in
  let d = descr () in
  let fimpl_base = d.file_naming mp ^ d.file_suffix in
  let fimpl = Filename.concat (output_directory_for_module ()) fimpl_base in
  (Some fimpl, Option.map (( ^ ) f) d.sig_suffix, id)

(** [with_context u f] is [f u] with lowering reading the unit's context
    [u] ({!Core_to_cpp.Lowering_state.unit_context}), a context the planning so far
    has added to. *)
let with_context cx (u : Unit_plan.Context.t) f =
  Core_to_cpp.Lowering_state.with_unit_facts cx {(Core_to_cpp.Lowering_state.unit_facts cx) with context = u} (fun () -> f u)

(** [with_plans p f] is [f ()] with lowering and rendering reading [p] as
    what the backend's passes decided about the unit
    ({!Core_to_cpp.Lowering_state.plans}), a value each of those passes adds to. *)
let with_plans cx (p : Unit_plan.Cpp_state.plans) f =
  Core_to_cpp.Lowering_state.with_unit_facts cx {(Core_to_cpp.Lowering_state.unit_facts cx) with plans = p} f

(** [with_plan u acc f] is {!with_context} of the unit's context [u]
    holding the facts [acc] holds ({!Accumulated_plan.context}). *)
let with_plan cx u acc f = with_context cx (Accumulated_plan.context acc u) f

(** The steps of {!plan_layout}, in order. *)
let prepare_layout = "prepare"
let plan_names = "plan_names"
let plan_referenced_names = "plan_referenced_names"
let plan_field_names = "plan_field_names"
let plan_pointer_fields = "plan_pointer_fields"
let plan_unmerged_wrappers = "plan_unmerged_wrappers"
let plan_concept_prerequisites = "plan_concept_prerequisites"
let plan_promoted_inductives = "plan_promoted_inductives"
let plan_accessors = "plan_accessors"
let plan_nested_structs = "plan_nested_structs"
let plan_scopes = "plan_scopes"
let plan_instance_promoted_types = "plan_instance_promoted_types"
let elaborate_calls = "elaborate_calls"
let plan_callables = "plan_callables"
let decide_callables = "decide_callables"

let layout_pass_names =
  [ prepare_layout;
    plan_names;
    plan_referenced_names;
    plan_field_names;
    plan_pointer_fields;
    plan_unmerged_wrappers;
    plan_concept_prerequisites;
    plan_scopes;
    plan_promoted_inductives;
    plan_accessors;
    plan_nested_structs;
    plan_instance_promoted_types;
    elaborate_calls;
    plan_callables;
    decide_callables ]

(** Settle the unit's layout -- where each declaration lives and what it is
    called ({!Core_plan.Module_plan}) -- then the names of the modules and the globals
    it declares, in declaration order ({!Emit.Files.plan_module_names},
    {!Emit.Files.plan_names}), and those it refers to
    ({!Emit.Files.plan_referenced_names}), and of its constructors' fields
    ({!Emit.Files.plan_field_names}), which of those fields are stored behind the
    pointer ({!Emit.Files.plan_pointer_fields}), which wrapper structs hold
    declarations ({!Emit.Files.plan_unmerged_wrappers}), which elements the
    concepts cannot be read without, the module plan's last fact
    ({!Emit.Files.plan_concept_prerequisites}), which constants are
    accessor functions ({!Emit.Files.plan_accessors}), and how a definition written
    outside its struct's body names the struct ({!Emit.Files.plan_scopes}), then
    elaborate every call of the unit and bind the elaborations
    ({!Core_plan.Elaborate.structure}), so that planning the callables reads
    them as emission does, then plan the callable of each
    function and method a render will generate.  Each decision a later one
    or a reader asks about is in the unit's context [u] for the rest of the
    unit as soon as it is taken (lowering reads it through
    {!with_context}): added to [acc], what the unit and the earlier units
    of its extraction decided ({!with_plan}), or, for the scopes and the
    callables, the unit's own.  Hands all of them, with the
    callables assumed of the functions that have no plan, the elaborations,
    and [acc] with the unit's decisions, to [k], which runs lowering with
    the elaborations.  Under [CRANE_CHECK_IR] the callables are
    planned a second time with every list reversed, and the two must agree:
    a head is a function of its declaration, not of what was planned before
    it.  Runs in the planning phase, which is the one that names modules.
    [u] is the unit's context, which [k] is handed with the callable plans
    in it. *)
let plan_layout cx u (acc : Accumulated_plan.t) struc k =
  Base.Pipeline_trace.event "layout" prepare_layout;
  let modules, name_resolution, analysis = Emit.Files.prepare_structure cx u struc in
  let acc = {acc with modules = Core_plan.Module_plan.extend acc.modules modules} in
  with_plans cx {Unit_plan.Cpp_state.no_plans with analysis = Some analysis} @@ fun () ->
  with_plan cx {u with names = Some name_resolution} acc @@ fun u ->
  Base.Pipeline_trace.event "layout" plan_names;
  let module_names = Emit.Files.plan_module_names struc in
  let names = Emit.Files.plan_names struc in
  Base.Pipeline_trace.event "layout" plan_referenced_names;
  let referenced_names = Emit.Files.plan_referenced_names struc in
  Base.Pipeline_trace.event "layout" plan_field_names;
  let field_names = Emit.Files.plan_field_names struc in
  Base.Pipeline_trace.event "layout" plan_pointer_fields;
  let pointer_fields = Emit.Files.plan_pointer_fields cx struc in
  let acc = {acc with pointer_fields = Core_plan.Pointer_fields.add acc.pointer_fields pointer_fields} in
  with_plan cx u acc @@ fun u ->
  Base.Pipeline_trace.event "layout" plan_unmerged_wrappers;
  let unmerged_wrappers = Emit.Files.plan_unmerged_wrappers cx () in
  let acc =
    { acc with
      unmerged_wrappers =
        List.fold_left (fun m (name, mp) -> CString.Map.add name mp m) acc.unmerged_wrappers unmerged_wrappers }
  in
  with_plan cx u acc @@ fun u ->
  Base.Pipeline_trace.event "layout" plan_concept_prerequisites;
  let modules = Emit.Files.plan_concept_prerequisites cx modules struc in
  let acc = {acc with modules = Core_plan.Module_plan.extend acc.modules modules} in
  with_plan cx u acc @@ fun u ->
  Base.Pipeline_trace.event "layout" plan_scopes;
  let scopes = Emit.Files.plan_scopes cx struc in
  with_context cx {u with scopes = Core_plan.Scope_plan.bound_of scopes} @@ fun u ->
  Base.Pipeline_trace.event "layout" plan_promoted_inductives;
  let promoted_inductives = Emit.Files.plan_promoted_inductives u struc in
  let acc =
    { acc with
      promoted_inductives =
        List.fold_left (fun s r -> Core.Ref.User.Set.add r s) acc.promoted_inductives promoted_inductives }
  in
  with_plan cx u acc @@ fun u ->
  Base.Pipeline_trace.event "layout" plan_accessors;
  let accessors = Emit.Files.plan_accessors cx u struc in
  let acc = {acc with accessors = List.fold_left Unit_plan.Cpp_state.add_accessor_ref acc.accessors accessors} in
  with_plan cx u acc @@ fun u ->
  Base.Pipeline_trace.event "layout" plan_nested_structs;
  let nested_structs = Emit.Files.plan_nested_structs cx struc in
  let acc =
    {acc with nested_structs = List.fold_left Unit_plan.Cpp_state.add_nested_struct_name acc.nested_structs nested_structs} in
  with_plan cx u acc @@ fun u ->
  Base.Pipeline_trace.event "layout" plan_instance_promoted_types;
  let instance_promoted_types = Emit.Files.plan_instance_promoted_types cx struc in
  let acc =
    { acc with
      instance_promoted_types =
        List.fold_left
          (fun m (r, bindings) -> Core.Ref.Can.Map.add r bindings m)
          acc.instance_promoted_types instance_promoted_types }
  in
  with_plan cx u acc @@ fun u ->
  Base.Pipeline_trace.event "layout" elaborate_calls;
  let elaborations =
    Core_to_cpp.Lowering_state.generating_outside_modules cx @@ fun () ->
    Core_plan.Elaborate.structure
      ~methods:(fun kn ind -> List.map (fun (_, vars, candidate) -> (vars, candidate)) (Emit.Files.registered_methods
        cx kn ind))
      struc
  in
  Core_to_cpp.Lowering_state.with_unit_facts cx { (Core_to_cpp.Lowering_state.unit_facts cx) with elaborations = Some elaborations }
  @@ fun () ->
  Base.Pipeline_trace.event "layout" plan_callables;
  let ((callables, instance_methods) as planned), (frames, concepts) = Emit.Files.plan_callables cx struc in
  if
    Sys.getenv_opt "CRANE_CHECK_IR" <> None
    &&
    let (callables', instance_methods'), _ = Emit.Files.plan_callables cx ~reversed:true struc in
    not
      ( Target_plan.same_callables callables callables'
      && Target_plan.same_instance_methods instance_methods instance_methods' )
  then CErrors.anomaly Pp.(str "Crane: planning the callables in reverse order decided differently.");
  with_plans cx {(Core_to_cpp.Lowering_state.plans cx) with frames; concepts} @@ fun () ->
  let assumed =
    Core_to_cpp.Lowering_state.generating_outside_modules cx (fun () -> Core_to_cpp.Calls.assumed_callables cx struc
      callables) in
  Base.Pipeline_trace.event "layout" decide_callables;
  let decided =
    Core_plan.Callable_abi.decide ~earlier_modes:acc.callable_modes ~callables ~assumed ~instance_methods ()
  in
  List.iter
    (fun abi ->
      Option.iter
        (fun (r : Core_plan.Callable_abi.receiver) ->
          Core_plan.Method_registry.settle_returns_any (Unit_plan.Cpp_state.get_method_registry ())
            (Core_plan.Callable_abi.callee abi) (Base.Type_util.type_is_erased r.ret) )
        (Core_plan.Callable_abi.receiver abi) )
    callables;
  let acc = {acc with callable_modes = Core_plan.Callable_abi.decided_modes decided} in
  let u = {u with Unit_plan.Context.callables = decided} in
  with_context cx u @@ fun u ->
  k u acc
  ( modules,
    { Target_plan.module_names;
      names;
      referenced_names;
      field_names;
      pointer_fields;
      unmerged_wrappers;
      promoted_inductives;
      accessors;
      nested_structs;
      scopes;
      instance_promoted_types },
    planned,
    assumed,
    elaborations,
    name_resolution )

(** The tables' sizes ({!Base.Table.census}), and how many names emission had
    decided ({!Base.Common.names_decided_while_emitting}), at one point of a
    unit's extraction. *)
type checkpoint = {
  census : (string * int) list;
  names_decided : int;
}

let checkpoint () =
  { census = Base.Table.census (); names_decided = List.length (Base.Common.names_decided_while_emitting ()) }

(** The tables that grew from [before] to [after], with how much. *)
let grown before after =
  List.filter_map
    (fun (name, n) ->
      match List.assoc_opt name before.census with
      | Some m when n > m -> Some (name, n - m)
      | None when n > 0 -> Some (name, n)
      | _ -> None )
    after.census

(** Under [CRANE_TRACE_PIPELINE], report what the tables gained from
    [before] to now, while the files were rendered: the headers their text
    demands. *)
let report_decided_while_rendering before =
  if Base.Pipeline_trace.enabled () then
    let grown = grown before (checkpoint ()) in
    Base.Pipeline_trace.event "emit"
      ( "decided while rendering: "
      ^ if grown = [] then "nothing"
        else String.concat ", " (List.map (fun (name, n) -> Printf.sprintf "%s +%d" name n) grown) )

(** The tables generating output ahead of the files may add to: customs
    and lifted helper names. Headers are returned as a value. *)
let generation_products = [ "written_customs"; "ref_renaming"; "mp_renaming"; "global_ids"]

let rendering_products = []

(** Check that generating output decided nothing the plan should have, and
    that rendering it decided nothing at all.

    Every decision about the shape of the code -- a name, a field, whether a
    wrapper merged -- is taken while planning, and generating output only
    reads them.  A table that has grown since planning ended holds a decision
    that emission made, which an earlier use of the same declaration could
    not have seen.  Generation, from [planned] to [generated],
    names the helpers it lifts out of the bodies it translates
    as it lifts them; any other name it decided is one the plan missed.
    Every body is generated, and every header it needs demanded, before the
    files are rendered, so from [generated] on nothing may be added.

    Reported under [CRANE_CHECK_IR]. *)
let check_no_late_decisions ~planned ~generated =
  report_decided_while_rendering generated;
  if Sys.getenv_opt "CRANE_CHECK_IR" <> None then begin
    let late ~stage what =
      CErrors.user_err
        Pp.(
          str "Crane: " ++ what ++ str " while " ++ str stage
          ++ str ".  Decisions belong to planning; a use rendered before \
                  this one could not have seen it." )
    in
    let check ~stage products before after =
      List.iter
        (fun (name, n) ->
          if not (List.mem name products) then
            late ~stage Pp.(int n ++ str " entries were added to '" ++ str name ++ str "'") )
        (grown before after)
    in
    let rendered = checkpoint () in
    check ~stage:"output was being generated" generation_products planned generated;
    check ~stage:"the files were being rendered" rendering_products generated rendered;
    List.iteri
      (fun i decided ->
        let stage =
          if i < generated.names_decided then "output was being generated"
          else "the files were being rendered"
        in
        match decided with
        | Base.Common.Global_name r when i < generated.names_decided && Option.has_some (Base.Lifted.of_ref r) -> ()
        | Base.Common.Global_name r ->
          late ~stage Pp.(str "the name of " ++ str (Base.Table.kername_of_global r) ++ str " was decided")
        | Base.Common.Module_name mp ->
          late ~stage Pp.(str "the name of module " ++ str (ModPath.to_string mp) ++ str " was decided") )
      (Base.Common.names_decided_while_emitting ())
  end

(** {2 Extraction of a ml struct to a file} *)

(** For Recursive Extraction, writing directly on stdout won't work with
    rocqide, we use a buffer instead *)

let buf = Buffer.create 1000

(** Creates a [Format.formatter] writing the printer's text to [b], or
    discarding it in dry-run mode.  The margin is unbounded: where the
    printer's boxes would break is not where the C++ breaks, which
    {!laid_out} decides. *)
let formatter dry b =
  let ft =
    if dry then
      Format.make_formatter (fun _ _ _ -> ()) (fun _ -> ())
    else
      Format.formatter_of_buffer b
  in
  (* We never want to see ellipsis ... in extracted code *)
  Format.pp_set_max_boxes ft max_int;
  Format.pp_set_margin ft 1_000_000;
  (* note: max_indent should be < margin above, otherwise it's ignored *)
  Format.pp_set_max_indent ft 999_990;
  ft

(** Returns the user-set file comment, or [None] if empty. *)
let get_comment () =
  let s = file_comment () in
  if String.is_empty s then None else Some s

(** The printer's text [raw], for the file [file] if any, laid out
    ({!Emit.Layout.layout}), or kept as written under
    [Set Crane Format Style "None"].  Text the layout fails on is kept as
    written, with a warning: it is still the C++ the printer meant. *)
let laid_out ?(file = "") raw =
  if Base.Table.format_style () = "None" then
    raw
  else
    match Emit.Layout.layout ~file raw with
    | text -> text
    | exception (Sys.Break as e) -> raise e
    | exception e ->
      Feedback.msg_warning
        Pp.(
          str "could not lay out" ++ spc ()
          ++ str (if file = "" then "the generated code" else file)
          ++ str ":" ++ spc ()
          ++ str (Printexc.to_string e)
          ++ str ";" ++ spc () ++ str "leaving it as printed" );
      raw

(** Writes the printer's text in [b] to [file], laid out. *)
let write_laid_out file b =
  let text = laid_out ~file (Buffer.contents b) in
  Out_channel.with_open_bin file (fun oc -> Out_channel.output_string oc text)

(** Keep the image's timestamp on re-extraction when its bytes agree,
    so a build using file dependencies can keep the object too. *)
let write_bake_image file preamble image =
  let unchanged =
    try
      In_channel.with_open_bin file (fun ic ->
          In_channel.length ic = Int64.of_int (String.length preamble + String.length image)
          && In_channel.really_input_string ic (String.length preamble) = Some preamble
          && String.equal (In_channel.input_all ic) image )
    with Sys_error _ -> false
  in
  if not unchanged then
    Out_channel.with_open_bin file (fun oc ->
        Out_channel.output_string oc preamble;
        Out_channel.output_string oc image )

(** Filter applied to [opened_libraries ()] in [print_structure_to_file] to
    prune back-edges in the inter-module include graph during separate
    extraction.  A back-edge exists when module X includes module Y but Y is
    topologically earlier than X (Y comes before X in the extraction order and
    therefore Y's content is already (or will be) included when X is compiled).
    The default is no-op; [separate_extraction] sets it for the module it
    prints, and puts the default back however the print leaves. *)
let opened_filter : (ModPath.t -> bool) ref = Base.State.cell Base.State.Extraction (fun _ -> true)

(** Under [CRANE_COUNT_GENERATION], report how many top-level bodies each
    phase generated for the unit written to [fn]. *)
let report_body_generations fn =
  if Sys.getenv_opt "CRANE_COUNT_GENERATION" <> None then
    Feedback.msg_notice
      Pp.(
        str "Crane: bodies generated for "
        ++ str (Option.default "<stdout>" fn)
        ++ str ": "
        ++ prlist_with_sep (fun () -> str ", ")
             (fun (p, n) -> str (phase_name p) ++ str " " ++ int n)
             (Core_to_cpp.Lower_decl.body_generation_counts ()) )

(** [Core_passes.Modutil.optimize_struct], one body for coinciding definitions, a
    recursive function specialized to the lambda a definition passes it,
    the knot of a well-founded recursion tied directly, every read of a
    local its own, and the open types of local definitions
    minted: the rewrites the program goes through before it is frozen. *)
let core_passes cx to_appear : Core.Program.extracted Base.Pipeline_trace.pass list =
  let open Base.Pipeline_trace in
  [ pass "rank_storage" Core_passes.Rank_storage.structure;
    (* An action a definition takes is taken suspended, so it runs where the
       definition runs it, before anything inlines or simplifies. *)
    pass "suspended_actions" Core_passes.Suspended_actions.structure;
    pass "modutil" (Core_passes.Modutil.optimize_struct to_appear);
    (* An instance written inline in an instance's field is declared on its
       own, ahead of the instance, so that it has a struct to be named by. *)
    pass "instance_fields" Core_passes.Instance_fields.structure;
    (* A module a functor application takes declares its inline customs as
       members forwarding to the replacement text, which the functor's
       concept asks its struct for. *)
    pass "functor_argument_members" Core_passes.Functor_argument_members.structure;
    (* A match on a variable a match around it took apart takes the branch
       known to apply. *)
    pass "known_constructors" Core_passes.Known_constructors.structure;
    (* Which inductives are shared variants is a property of their
       declarations, final from here; the method registry {!Core_plan.Normalize} builds
       already asks. *)
    effect_ "shared_variants" Core_plan.Structure.register_shared_variants;
    pass "dedup" Core_passes.Dedup.structure;
    pass "specialize" Core_passes.Specialize.structure;
    pass "knot" Core_passes.Knot.structure;
    pass "continuations" Core_passes.Specialize.continuations;
    pass "fix_shape" Core_passes.Fix_shape.structure;
    pass "prune" (Core_passes.Modutil.prune to_appear);
    pass "fresh_occurrences" Core_passes.Fresh_occurrences.structure;
    effect_ "unsupported_operations" Core_passes.Unsupported_operations.structure;
    effect_ "local_types" (Core_passes.Local_types.structure (Core_to_cpp.Calls.local_types_lowering cx));
    effect_ "ir_check" Core_passes.Check.structure ]

(** A translation context nothing has been lowered in yet, quoting finished
    types in its reports as the printer spells them. *)
let translation_context () =
  Core_to_cpp.Lowering_state.create ~pp_cpp_type:(fun u plans lead tvars ty -> Emit.Print.pp_cpp_type u plans lead tvars ty) ()

let core_pass_names =
  let cx = translation_context () in
  Base.Pipeline_trace.names (core_passes cx ([], []))

let normalize_pass_names = Core_plan.Normal_form.pass_names

(** Under [CRANE_TRACE_PIPELINE], report the fingerprint of [struc]; under
    it or [CRANE_CHECK_IR], keep its elements' for
    {!check_structure_unchanged}. *)
let observed_fingerprint ~stage struc =
  if Base.Pipeline_trace.enabled () then
    Base.Pipeline_trace.event stage
      ("fingerprint " ^ Core.Fingerprint.to_hex (Core.Fingerprint.structure struc));
  if Base.Pipeline_trace.enabled () || Base.Probe.checking () then Some (Core.Fingerprint.elements struc)
  else None

(** Report the elements rendering changed, and under [CRANE_CHECK_IR] fail
    if there is one.

    Everything the plan records is a fact about one structure, and emission
    reads those facts back against the structure it is handed, so a structure
    that changes while it is rendered is read by emission as a different
    program from the one that was planned. *)
let check_structure_unchanged planned struc =
  Option.iter
    (fun before ->
      let changed =
        List.filter_map
          (fun ((l, fp), (_, fp')) -> if Core.Fingerprint.equal fp fp' then None else Some l)
          (List.combine before (Core.Fingerprint.elements struc))
      in
      List.iter
        (fun l -> Base.Pipeline_trace.event "emit" ("changed by rendering: " ^ Id.to_string l))
        changed;
      if changed <> [] then
        Base.Probe.violation "frozen program"
          Pp.(
            str "rendering changed "
            ++ prlist_with_sep pr_comma Id.print changed) )
    planned

(** [freeze core f]: [f] of the frozen program ({!Core_passes.Phase.freeze}),
    normalized ({!Core_plan.Normal_form}), lowered with the facts the whole of
    it is analysed for -- which definitions only throw, which parameters
    are owned, settled across calls, how each function recurses
    ({!Program_facts.analyze_program}), and handed with what loop lowering
    reads of that analysis ({!Core_to_control.Loop_facts}). *)
let freeze cx core f =
  let frozen = Core_passes.Phase.freeze core in
  Base.Core_util.with_supply (Core_passes.Phase.open_supply frozen) @@ fun () ->
  Base.Table.with_frozen_index (Core_passes.Phase.types frozen) @@ fun () ->
  let normalized, program =
    Core_to_cpp.Lowering_state.generating_outside_modules cx @@ fun () ->
    let lowering =
      { Core_plan.Normalize.app_result_type = (fun f args -> Core_to_cpp.Calls.core_app_result_type cx f args);
        suspension = Core_to_cpp.Suspension.suspension cx }
    in
    let normalized = Core_plan.Normal_form.normalize lowering frozen in
    Base.Pipeline_trace.event "core" "analyze_program";
    (normalized, Program_facts.analyze_program cx normalized)
  in
  Core_to_cpp.Lowering_state.with_program_facts cx (Program_facts.lowering program) @@ fun () ->
  f {Core_to_control.Loop_facts.none with recursion = program.recursion; control = program.control} normalized

(** The extracted structure [struc] through the Core passes
    ({!core_pass_names}), keeping what [to_appear] names: the program a
    normal extraction freezes.  Proof display freezes its term as extracted
    ({!show_extraction}). *)
let optimize_struct cx to_appear struc =
  let struc = Base.Pipeline_trace.run ~stage:"core" (core_passes cx to_appear) struc in
  if Base.Pipeline_trace.enabled () then ignore (observed_fingerprint ~stage:"core" struc);
  Core_passes.Phase.extracted struc

(** The steps of {!analyze_and_plan}, in order. *)
let analyze_program = "analyze_program"
let plan_target = "plan_target"
let record_kinds = "record_kinds"
let plan_pass_names = [analyze_program; plan_target; record_kinds]

(** Analyse the unit's structure ({!Program_facts}), decide what the backend
    makes of it ({!Target_plan}), and record the inductive kinds it decided
    in the structure ({!Target_plan.record_kinds}).  Both are values
    computed from the structure alone; under [CRANE_CHECK_IR] each is
    computed twice and the two must agree, which is what lets a plan stand
    for its input. *)
let analyze_and_plan struc =
  Base.Pipeline_trace.event "plan" analyze_program;
  let facts = Program_facts.analyze struc in
  Base.Pipeline_trace.event "plan" plan_target;
  let plan = Target_plan.plan facts struc in
  if Sys.getenv_opt "CRANE_CHECK_IR" <> None then begin
    let facts' = Program_facts.analyze struc in
    if
      not
        (Program_facts.equal facts facts'
        && Target_plan.equal plan (Target_plan.plan facts' struc))
    then CErrors.anomaly Pp.(str "Crane: planning the same structure twice decided differently.")
  end;
  Base.Pipeline_trace.event "plan" record_kinds;
  Target_plan.record_kinds plan struc;
  (facts, plan)

(** What a unit decides about its structure before its layout, in order.
    [namespace] is the C++ namespace of a separately extracted file. *)
let unit_passes ~namespace ~config : Core.Program.t Base.Pipeline_trace.pass list =
  let open Base.Pipeline_trace in
  [ (* The customs the program names decide whether this unit can spawn a
       thread, which is what resolves a [Crane NonAtomicRc] or [Crane
       SingleThreaded] request. *)
    effect_ "non_atomic_rc" (fun _ -> Base.Table.check_non_atomic_rc_request config);
    (* In separate extraction, cross-module references are fully qualified
       ([Datatypes::List] rather than [List]). *)
    effect_ "cross_file_qualification" (fun _ ->
        if namespace <> None then Base.Common.set_force_cross_file_qualification () ) ]

let unit_pass_names =
  Base.Pipeline_trace.names (unit_passes ~namespace:None ~config:(Base.Table.unit_config ~names:Core.Ref.User.Set.empty))

(** The steps of {!plan_representation}, in order. *)
let template_kinds = "template_kinds"
let represent_pass_names = [template_kinds]

(** The steps run on the unit's Core once its target is planned, in order. *)
let plan_foreign_callables = "plan_foreign_callables"
let elaborate_pass_names = [plan_foreign_callables]

(** Plan the foreign and projected callables of a laid-out unit before
    handing it to generation. *)
let elaborate_unit cx (u : Unit_plan.Context.t) ~names ~scopes elaborations =
  Core_to_cpp.Lowering_state.generating_outside_modules cx @@ fun () ->
  Base.Pipeline_trace.event "elaborate" plan_foreign_callables;
  Unit_plan.Context.prepare_generation u ~names ~scopes ~elaborations
    ~foreign_abi:(Core_to_cpp.Calls.callee_abi cx ~instances:0)
    ~projection_abi:Core_to_cpp.Calls.projection_abi

(** Decide the kinds of the template parameters of the unit's inductives and
    type aliases, into [plan].  They are decided from the inductive kinds
    {!analyze_and_plan} recorded, so after it.  Deciding records each as it
    goes, which is what the readers of {!Cpp_ir.Tparam_kinds} take (see
    {!Emit.Entities.template_kinds}); under [CRANE_CHECK_IR] they are decided a
    second time, against the first's, and the two must agree. *)
let plan_representation cx plan struc =
  Base.Pipeline_trace.event "represent" template_kinds;
  let kinds = Emit.Entities.template_kinds cx struc in
  let plan = Target_plan.with_template_kinds plan kinds in
  if
    Sys.getenv_opt "CRANE_CHECK_IR" <> None
    && not (Target_plan.equal plan (Target_plan.with_template_kinds plan (Emit.Entities.template_kinds cx struc)))
  then CErrors.anomaly Pp.(str "Crane: planning the same structure twice decided differently.");
  plan

(** Under [CRANE_CHECK_IR], once the unit is rendered: that what the plan
    decided is still what the extracted environment, the template-parameter
    kinds and the decided names record, and that the promoted inductives
    and the nested structs rendered are exactly the planned ones. *)
let check_against_plan (plan : Target_plan.t) =
  if Sys.getenv_opt "CRANE_CHECK_IR" <> None then begin
    let fail what =
      CErrors.anomaly Pp.(str ("Crane: the recorded " ^ what ^ " no longer agree with the plan."))
    in
    Target_plan.check_kinds_recorded plan;
    List.iter
      (fun (r, kinds) -> if not (Cpp_ir.Tparam_kinds.equal (Cpp_ir.Tparam_kinds.recorded r) kinds) then
        fail "template-parameter kinds")
      plan.template_kinds;
    List.iter
      (fun (mp, s) ->
        if not (Option.equal String.equal (Base.Common.decided_module_name mp) (Some s)) then fail "module names" )
      plan.representation.module_names;
    List.iter
      (fun (r, s) ->
        if not (Option.equal String.equal (Base.Common.decided_global_name r) (Some s)) then fail "global names" )
      (plan.representation.names @ plan.representation.referenced_names);
    List.iter
      (fun (c, ids) ->
        let ctor = Base.Type_util.ctor_struct_name_of_ref c in
        List.iteri
          (fun j id ->
            if not (Id.equal (Base.Common.lookup_ctor_field_name ~owner:c ctor j) id) then fail "constructor field names" )
          ids )
      plan.representation.field_names;
    let describe (name, owner) =
      name ^ " ("
      ^ ( match owner with
        | Unit_plan.Cpp_state.Global r -> Pp.string_of_ppcmds (GlobRef.print r)
        | Unit_plan.Cpp_state.Module mp -> ModPath.to_string mp )
      ^ ")"
    in
    let mem (n, o) l = List.exists (fun (n', o') -> String.equal n n' && Unit_plan.Cpp_state.nested_struct_owner_equal o o') l in
    let promoted = plan.representation.promoted_inductives and rendered = !Unit_plan.Cpp_state.rendered_promotions in
    let has r l = List.exists (GlobRef.UserOrd.equal r) l in
    List.iter
      (fun r ->
        if not (has r promoted) then
          fail ("promoted inductives: rendered but not planned " ^ Pp.string_of_ppcmds (GlobRef.print r)) )
      rendered;
    List.iter
      (fun r ->
        if not (has r rendered) then
          fail ("promoted inductives: planned but not rendered " ^ Pp.string_of_ppcmds (GlobRef.print r)) )
      promoted;
    let planned = plan.representation.nested_structs and printed = !Unit_plan.Cpp_state.printed_nested_structs in
    List.iter
      (fun x -> if not (mem x planned) then fail ("nested structs: printed but not planned " ^ describe x)) printed;
    if printed <> [] then
      List.iter
        (fun x -> if not (mem x printed) then fail ("nested structs: planned but not printed " ^ describe x))
        planned
  end

(** Whether the unit [struc] declares a reference: an inductive of its, a
    constructor, a record field, a constant, a module type's specification;
    a functor's body included. *)
let declares struc =
  let declared = ref Core.Ref.User.Set.empty in
  let add r = declared := Core.Ref.User.Set.add r !declared in
  let inductive kn (ind : Core.Inductive.t) =
    ( match ind.kind with
    | Core.Inductive.Kind.Record fields | Core.Inductive.Kind.Type_class fields ->
      List.iter (fun (f : Core.Record.Field.t) -> Option.iter add f.projection) fields
    | Core.Inductive.Kind.Inductive | Core.Inductive.Kind.Coinductive -> () );
    Array.iteri
      (fun i (p : Core.Inductive.Packet.t) ->
        add (GlobRef.IndRef (kn, i));
        Array.iteri (fun j _ -> add (GlobRef.ConstructRef ((kn, i), j + 1))) p.constructor_argument_types )
      ind.packets
  in
  Core_passes.Modutil.struct_iter
    (function
      | Core.Decl.Inductive {entity = kn; definition = ind} -> inductive kn ind
      | Core.Decl.Type_alias {entity = r; _} | Core.Decl.Value {entity = r; _} -> add r
      | Core.Decl.Recursive_group fds ->
        Core.Nonempty.iter (fun (fd : Core.Recursion.Definition.t) -> add fd.entity) fds )
    (function
      | Core.Signature.Declaration.Inductive {entity = kn; definition = ind} -> inductive kn ind
      | Core.Signature.Declaration.Type {entity = r; _} | Core.Signature.Declaration.Value {entity = r; _} -> add r )
    ignore struc;
  fun r -> Core.Ref.User.Set.mem r !declared

(** The library whose file comment opens a unit's header: the one being
    compiled where the unit emits a module of it, else the library of the
    unit's last module, the one its dependencies precede. *)
let unit_library core =
  let files = List.map (fun (mp, _) -> Names.ModPath.dp mp) (Core_plan.Normal_form.structure core) in
  let current = Lib.library_dp () in
  if List.exists (Names.DirPath.equal current) files then current
  else match List.rev files with dp :: _ -> dp | [] -> current

(** Renders an entire Core structure to C++ header and implementation files:
    plans the unit over what the units before it decided ([earlier], bound
    for the whole unit), renders each file once, checks the result against
    the plan, then writes and formats them.  Returns what the next unit of
    a separate extraction starts from ({!Accumulated_plan.for_next_unit}). *)
let print_structure_to_file cx ?(namespace = None) ?(unit_includes = []) ?(prunable = fun _ -> false)
    ?(report_unused = ignore) ?(read_files = fun _ -> None) ?(separate_images = false)
  ?(earlier = Accumulated_plan.start ~accessors:Unit_plan.Cpp_state.no_accessors)
    (fn, si, mo) dry (loops : Core_to_control.Loop_facts.t) (core : Core_plan.Normal_form.t) =
  Base.Table.with_header_observations @@ fun observed_headers ->
  let dry = dry || Base.Probe.census_dry () in
  Base.Probe.census_unit ();
  let struc = Core_plan.Normal_form.structure core in
  Buffer.clear buf;
  let d = descr () in
  (* Empties every per-file cell, the mutual-recursion registry among them,
     before this unit is planned and rendered.  Everything until planning
     ends is planning, whatever the previous unit left the phase at. *)
  reset_renaming_tables ();
  let unsafe_needs =
    {
      Emit.Backend.erased_values = struct_ast_search Base.Core_util.is_erased_value struc;
      erased_types = struct_type_search Base.Core_util.is_erased_type struc;
      unknown_types = struct_type_search (( == ) Core.Type.Unknown) struc;
      magic = false;
    }
  in
  (* The unit's context holds what the earlier units decided from the
     start; its configuration is its plan's. *)
  with_plan cx (Unit_plan.Cpp_state.with_std_names (Unit_plan.Context.detached ())) earlier @@ fun u ->
  let facts, plan = analyze_and_plan struc in
  let u = Unit_plan.Cpp_state.with_std_names {u with config = plan.config; loops = {loops with effects = facts.effects}} in
  Core_to_cpp.Lowering_state.with_unit_facts cx
    { higher_order_projections = facts.higher_order_projections;
      effects = facts.effects;
      elaborations = None;
      context = u;
      plans = Unit_plan.Cpp_state.no_plans }
  @@ fun () ->
  ignore (Base.Pipeline_trace.run ~stage:"unit" (unit_passes ~namespace ~config:plan.config) struc);
  let plan = plan_representation cx plan struc in
  let planned = observed_fingerprint ~stage:"unit" struc in
  plan_layout cx u earlier struc @@ fun u acc (modules, representation, callables, assumed, elaborations, name_resolution) ->
  let plan = Target_plan.with_layout plan modules representation callables assumed in
  let generation = elaborate_unit cx u ~names:name_resolution ~scopes:representation.scopes elaborations in
  Core_to_cpp.Lowering_state.with_generation_plan cx generation @@ fun () ->
  let u = Unit_plan.Context.planned_context generation in
  let planned_checkpoint = checkpoint () in
  (* Both bodies are rendered before either file is opened.  A preamble has to
     say what the body it precedes demands -- which headers it includes, which
     unsafe features it uses -- and the body is the only thing that knows.
     Rendering first and writing after lets the preamble follow from the body
     that is actually written. Header requirements come from generation and
     the printing checks compare them with observed header uses.

     Neither render may depend on the other having run, so
     [CRANE_RENDER_ORDER=intf-first] renders the header first: an order
     dependence then shows as a difference in the generated files.  Nor may
     a render depend on having run before: [CRANE_RENDER_TWICE] renders both
     files again once both are rendered, and fails unless each comes out the
     same: rendering is a function of the frozen plan alone. *)
  (* The structure the files write, once generating ahead has decided which
     types nothing written names ({!Emit.Unused_types}). *)
  let intf_first = Sys.getenv_opt "CRANE_RENDER_ORDER" = Some "intf-first" in
  (* Every function is generated before either render, reading the plans
     emission reads, and each pass is handed the position it plans for. *)
  end_planning ();
  Base.Pipeline_trace.event "emit" "generate_ahead";
  let written, program, headers = Emit.Files.generate_ahead cx generation ~prunable struc in
  let unused = Emit.Unused_types.unused_in ~written struc in
  report_unused unused;
  let plans = Core_to_cpp.Lowering_state.plans cx in
  with_plans cx {plans with analysis = Option.map (Emit.Unused_types.analysis_without unused) plans.analysis}
  @@ fun () ->
  Base.Common.plan_written_files (Emit.Files.files_named_ahead cx u program written);
  Base.Table.plan_written_customs (Emit.Files.customs_written_ahead cx u program);
  Base.Table.check_written_mapping_headers ();
  Emit.Files.plan_function_reads program;
  Base.Pipeline_trace.event "emit" "plan_file_layout";
  Emit.Files.plan_file_layout cx u program written;
  Base.Pipeline_trace.event "emit" "plan_ctor_aliases";
  let ctor_aliases = Emit.Files.plan_ctor_aliases cx program written in
  with_plans cx {(Core_to_cpp.Lowering_state.plans cx) with ctor_aliases = Some ctor_aliases} @@ fun () ->
  let generated_checkpoint = checkpoint () in
  let in_file_order impl intf =
    if intf_first then
      let header = intf () in
      (impl (), header)
    else
      let implementation = impl () in
      (implementation, intf ())
  in
  let prepare_impl () = d.prepare_impl cx program written in
  let prepare_intf () = d.prepare_intf cx program written in
  let print_impl file =
    Base.Pipeline_trace.event "emit" "render_impl";
    d.print_file file
  in
  let print_intf file =
    Base.Pipeline_trace.event "emit" "render_intf";
    d.print_file file
  in
  let prepare () = in_file_order prepare_impl prepare_intf in
  let print (impl, intf) =
    in_file_order (fun () -> print_impl impl) (fun () -> print_intf intf)
  in
  let (impl, intf) as files = prepare () in
  let body_impl, body_hstruct = print files in
  if Sys.getenv_opt "CRANE_RENDER_TWICE" <> None then begin
    (* As documents: a string of one depends on the formatter's state. *)
    let same body again = Stdlib.compare body again = 0 in
    let (impl_file_again, intf_file_again) as again = prepare () in
    let impl_again, intf_again = print again in
    if not (same body_impl impl_again && same body_hstruct intf_again) then
      CErrors.anomaly
        Pp.(str "Crane: rendering " ++ str (Option.default "<stdout>" fn)
            ++ str " again gave another document.");
    let same_uses a b =
      Cpp_passes.Unit_program.equal_uses (Emit.Files.file_uses a) (Emit.Files.file_uses b)
    in
    if not (same_uses impl impl_file_again && same_uses intf intf_file_again) then
      CErrors.anomaly Pp.(str "Crane: preparing the files again used different declarations.")
  end;
  let uses = Cpp_passes.Unit_program.combine_uses (Emit.Files.file_uses impl) (Emit.Files.file_uses intf) in
  report_body_generations fn;
  Base.Table.check_written_headers ~required:headers ~observed:(observed_headers ());
  Base.Common.check_written_files ();
  Base.Table.check_concurrency_decided plan.config;
  check_no_late_decisions ~planned:planned_checkpoint ~generated:generated_checkpoint;
  Cpp_passes.Unit_program.check_against_plan ~declares:(declares struc) program uses;
  Cpp_passes.Unit_program.check_against_ahead program uses;
  check_against_plan plan;
  check_structure_unchanged planned struc;
  if Base.Pipeline_trace.enabled () then begin
    Base.Pipeline_trace.event "emit" (Core_plan.Elaborate.report elaborations);
    Base.Pipeline_trace.event "emit" (Core_plan.Effects.report facts.effects);
    Base.Pipeline_trace.event "emit" (Core_plan.Callable_abi.report_foreign u.callables)
  end;
  (* The images of the baked constants the unit declares ([Crane Bake]):
     declared in the header ahead of the namespace. *)
  let baked_here =
    let declared = declares struc in
    List.filter
      (fun (r, _) -> declared r && not (Base.Table.is_bake_root r))
      (Base.Table.baked_constants ())
  in
  (* An image computed from other runtime headers, another compiler or other
     [CRANE_BAKE_FLAGS] than these is refused, not emitted. *)
  Bake_inputs.check baked_here;

  let image_declaration (r, (b : Base.Table.baked)) =
    if separate_images then
      let scope, name = Base.Table.baked_descriptor ~reserved:Base.Common.is_reserved_cpp_name r in
      "namespace " ^ scope ^ " { extern const crane::bake::image " ^ name ^ "; }"
    else "extern const crane::bake::image " ^ b.symbol ^ ";"
  in
  let bake_decls =
    match baked_here with
    | [] -> mt ()
    | l ->
      str "#include \"crane_bake.h\"" ++ fnl ()
      ++ prlist (fun entry -> str (image_declaration entry) ++ fnl ()) l
      ++ fnl ()
  in
  let opened = List.filter !opened_filter (opened_libraries ()) in
  (* What the header itself includes.  In a separate extraction of a whole
     program ([read_files] knows what its initialisers read) it includes the
     files it names, and those of the values its unit's initialisers read, at
     any depth: a function's body is in another unit, and a value it reads has
     to be initialised by the unit running the initialiser that calls it
     ([[gnu::used]] inline, see the printer's [Variable]) -- before that
     initialiser, and so ahead of it in the header.  The implementation
     includes what is left.  Otherwise the header includes every file either
     of the unit's files names. *)
  let header_opened, header_headers, header_imports =
    match (List.map fst struc, fn) with
    | [mp], Some _ when not (is_bde ()) -> (
      match read_files mp with
      | None -> (opened, headers, get_custom_imports ())
      | Some read ->
        let named = Emit.Files.named_in_header cx u intf written in
        ( List.filter (fun mp -> ModPath.Set.mem mp named.files || ModPath.Set.mem mp read) opened
          @ List.filter (fun mp' -> not (List.exists (ModPath.equal mp') opened || ModPath.equal mp mp')) (ModPath.Set.elements read),
          (* The runtime headers fix the unit's policies together. *)
          List.filter
            (function Base.Table.Runtime _ -> true | Standard _ as h -> List.mem h named.headers)
            headers,
          Base.Table.custom_imports named.customs ) )
    | _ -> (opened, headers, get_custom_imports ())
  in
  let own_headers =
    let standard = List.filter_map (function Base.Table.Standard h -> Some h | Runtime _ -> None) in
    List.filter
      (fun h -> not (List.mem h (standard header_headers) || List.mem h header_imports))
      (CList.uniquize (standard headers @ get_custom_imports ()))
  in
  if Base.Probe.checking () then
    List.iter
      (fun mp ->
        if not (!opened_filter mp) then
          Base.Probe.violation "included files"
            Pp.(
              str "the unit names" ++ spc () ++ ModPath.print mp
              ++ spc ()
              ++ str "but does not include it: a later unit in the extraction order" ))
      (opened_libraries ());
  let ns_open =
    match namespace with
    | Some ns -> str ("namespace " ^ ns ^ " {") ++ fnl2 ()
    | None -> mt ()
  in
  let ns_close =
    match namespace with
    | Some ns -> fnl () ++ str ("} // namespace " ^ ns) ++ fnl ()
    | None -> mt ()
  in
  (* Print the implementation *)
  let impl = Buffer.create 65536 in
  let ft = formatter dry (if fn = None then buf else impl) in
  let comment = get_comment () in
  ( try
      (* The real printing of the implementation *)
      pp_with ft (header ~own:own_headers fn ());
      pp_with ft (d.preamble mo comment opened unsafe_needs);
      pp_with ft ns_open;
      pp_with ft body_impl;
      pp_with ft ns_close;
      (* If a [main] function returning a monad was found, it was renamed to
         [_main].  Generate a [main()] wrapper.  In reified mode the wrapper
         calls [_main()->run()] to execute the ITree; in sequential mode (monad
         erased) it just calls [_main()] directly. *)
      ( match Cpp_passes.Unit_program.entry_point program with
      | Some {name = main_name; struct_ = struct_qual; runs_tree = needs_run} ->
        let qualified_name =
          match struct_qual with
          | Some sn -> Id.print sn ++ str "::" ++ Id.print main_name
          | None -> Id.print main_name
        in
        let call =
          if needs_run then
            qualified_name ++ str "()->run();"
          else
            qualified_name ++ str "();"
        in
        (* What [Mapping.Std.Args] reads is recorded first; this file includes the
           header that declares it only where it reads it itself. *)
        let arguments = Base.Mapping_discovery.program_arguments_mapped () in
        let wrapper =
          str "\n" ++
          ( if arguments then
              str ("#include \"" ^ Cpp_ir.Crane_rt.arguments_header ^ "\"") ++ fnl2 () ++
              str "int main(int argc, char **argv) {" ++ fnl () ++
              str ("  " ^ Cpp_ir.Crane_rt.record_arguments ^ ";") ++ fnl ()
            else
              str "int main() {" ++ fnl () ) ++
          str "  " ++ call ++ fnl () ++
          str "  return 0;" ++ fnl () ++
          str "}" ++ fnl ()
        in
        pp_with ft wrapper
      | None -> () );
      Format.pp_print_flush ft ()
    with reraise ->
      Format.pp_print_flush ft ();
      raise reraise );
  if not dry then
    Option.iter
      (fun f ->
        write_laid_out f impl;
        (* Keep the writer's layout, which packs the words of long streams.
           A separate image needs the runtime types but no generated header.
           Its declaration gives the writer's const definition external
           linkage, and constinit makes it available to other units'
           initializers. The dot cannot be part of a Rocq library basename. *)
        if separate_images then begin
          let label = function
            | GlobRef.ConstRef c ->
              String.map
                (function ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_') as ch -> ch | _ -> '_')
                (Id.to_string (Constant.label c))
            | _ -> assert false
          in
          (* Compare case-insensitively for filesystems that fold case.
             A dot separates the suffix so it cannot be part of a label. *)
          let counts = Hashtbl.create (List.length baked_here) in
          List.iter
            (fun (r, _) ->
              let key = String.lowercase_ascii (label r) in
              Hashtbl.replace counts key (1 + Option.default 0 (Hashtbl.find_opt counts key)))
            baked_here;
          List.iter
            (fun (r, (b : Base.Table.baked)) ->
              let name = label r in
              let suffix =
                if Hashtbl.find counts (String.lowercase_ascii name) = 1 then name
                else
                  let start = String.rindex b.symbol '_' + 1 in
                  name ^ "." ^ String.sub b.symbol start (String.length b.symbol - start)
              in
              let file = Filename.chop_extension f ^ ".baked." ^ suffix ^ ".cpp" in
              let preamble =
                String.concat "\n"
                  ([ "// Baked Rocq constant: " ^ Base.Table.kername_of_global r;
                     "// Crane generated this file. Re-run Crane Bake to change the data.";
                     "";
                     "// The reader reconstructs the value from the 64-bit word stream.";
                     "// When present, text chunks hold string bytes and static blocks";
                     "// hold arrays that the reader can use directly.";
                     "// The descriptor at the end gives the pointer and count for each";
                     "// section, in this order: words, static blocks, text chunks.";
                     "" ]
                  @ runtime_defines plan.config
                  @ [ "#include \"crane_bake.h\"";
                      "";
                      "// Export the descriptor for the generated code that reads this image.";
                      image_declaration (r, b);
                      "";
                      "" ])
              in
              (* The writer always ends the image with the descriptor's
                 aggregate initializer. Rename that declaration alone,
                 leaving the cached payload and its private names intact. *)
              let brace = String.rindex b.image '{' in
              let start = String.rindex_from b.image brace '\n' + 1 in
              let scope, descriptor = Base.Table.baked_descriptor ~reserved:Base.Common.is_reserved_cpp_name r in
              let image =
                String.sub b.image 0 start
                ^ "\nnamespace " ^ scope ^ " {\n"
                ^ "constinit const crane::bake::image " ^ descriptor
                ^ String.sub b.image brace (String.length b.image - brace)
                ^ "} // namespace " ^ scope ^ "\n"
              in
              write_bake_image file preamble image;
              info_file file)
            baked_here
        end else if baked_here <> [] then begin
          let oc = open_out_gen [Open_wronly; Open_append; Open_binary] 0o644 f in
          Fun.protect ~finally:(fun () -> close_out oc) @@ fun () ->
          List.iter (fun (_, (b : Base.Table.baked)) -> output_string oc ("\n" ^ b.image)) baked_here
        end;
        info_file f )
      fn;
  (* Now, let's print the signature *)
  Option.iter
    (fun si ->
      let sig_buf = Buffer.create 65536 in
      let ft = formatter false sig_buf in
      ( try
          pp_with ft (spec_header ~unit_includes ~file_doc:(Emit.Docs.file (unit_library core)) ~config:plan.config ~headers:header_headers
                         ~imports:header_imports (Some si) ());
          pp_with ft (d.sig_preamble mo comment header_opened unsafe_needs);
          pp_with ft bake_decls;
          pp_with ft ns_open;
          pp_with ft body_hstruct;
          pp_with ft ns_close;
          Format.pp_print_flush ft ()
        with reraise ->
          Format.pp_print_flush ft ();
          raise reraise );
      write_laid_out si sig_buf;
      info_file si )
    (if dry then None else si);
  (* When extracting to the response window (no files), also print the signature
     part so users can see both .h and .cpp outputs. *)
  if (not dry) && fn = None && si = None then (
    let ft = formatter false buf in
    try
      pp_with ft (fnl2 () ++ str "/* Signature (.h) */" ++ fnl ());
      pp_with ft (spec_header ~unit_includes ~config:plan.config ~headers ~imports:(get_custom_imports ()) None ());
      pp_with ft (d.sig_preamble mo comment opened unsafe_needs);
      pp_with ft ns_open;
      pp_with ft body_hstruct;
      pp_with ft ns_close;
      Format.pp_print_flush ft ()
    with reraise ->
      Format.pp_print_flush ft ();
      raise reraise );
  (* Print the buffer content via Rocq standard formatter (ok with rocqide). *)
  if not (Int.equal (Buffer.length buf) 0) then (
    Feedback.msg_notice (str (laid_out (Buffer.contents buf)));
    Buffer.reset buf );
  (* Loopify records an outcome per recursive function but reports nothing as
     it goes: a function may be lowered more than once per unit, or lowered
     and then left as recursion when its group's partners were not all
     lowered, and only the last outcome recorded of it describes the code
     actually emitted.  Report now that they are all in, and only when the
     files are written.  A decline that [Set Crane Loopify Strict] makes an
     error removes the unit's files: the extraction failed, and leaves no
     output for a build to mistake for its result. *)
  if not dry then (
    try Control_to_cpp.Loopify.report_outcomes ~unit_name:(match fn with Some f -> Filename.basename f | None -> "") ()
    with reraise ->
      List.iter (fun f -> if Sys.file_exists f then Sys.remove f) (List.filter_map Fun.id [fn; si]);
      raise reraise );
  Accumulated_plan.for_next_unit acc

(*********************************************)
(** {2 Part III: the actual extraction commands} *)
(*********************************************)

(** Resets all extraction state: visit lists, tables, and renaming. *)
let reset () =
  Visit.reset ();
  reset_tables ();
  reset_renaming_tables ();
  Core.Extracted.Meta.thaw ()

(** Initializes the extraction environment, checking section scope and setting
    mode flags (modular/library/compute). *)
let init ?(compute = false) ?(inner = false) modular library =
  if not inner then check_inside_section ();
  set_keywords (descr ()).keywords;
  set_global_scope_keywords (descr ()).global_scope_keywords;
  set_modular modular;
  set_library library;
  set_extrcompute compute;
  Unit_plan.Cpp_state.reset_cpp_state ();
  (* Reset ALL C++ global state from previous extractions *)
  reset ();
  (* Typed mappings: which heads have an active instance.  Mappings are
     consulted while the environment is collected, so this comes first. *)
  Base.Mapping_discovery.discover ();
  Base.Table.check_typed_mapping_conflicts ()

(** Emits warnings about opaque constants and axioms encountered during
    extraction. *)
let warns () =
  warning_opaques (access_opaque ());
  warning_axioms ()

(* From a list of [reference], let's retrieve whether they correspond to modules
   or [global_reference]. Warn the user if both is possible. *)

(** Separates a list of qualified names into global references and module
    paths, warning when a name is ambiguous between both. *)
let rec locate_ref = function
  | [] -> ([], [])
  | qid :: l ->
    let mpo = try Some (Nametab.locate_module qid) with Not_found -> None
    and ro =
      try Some (Smartlocate.global_with_alias qid)
      with Nametab.GlobalizationError _ | UserError _ -> None
    in
    ( match (mpo, ro) with
    | None, None -> Nametab.error_global_not_found ~info:Exninfo.null qid
    | None, Some r ->
      let refs, mps = locate_ref l in
      (r :: refs, mps)
    | Some mp, None ->
      let refs, mps = locate_ref l in
      (refs, mp :: mps)
    | Some mp, Some r ->
      warning_ambiguous_name ?loc:qid.CAst.loc (qid, mp, r);
      let refs, mps = locate_ref l in
      (refs, mp :: mps) )

(** Derives the output source file path from extraction target. Resolves paths
    like _build/default/../../tests/basics/nat/nat.cpp to
    tests/basics/nat/Nat.v. Returns empty string if source file cannot be
    determined uniquely. *)
let derive_source_file filename =
  try
    let dir = Filename.dirname filename in
    let files = Sys.readdir dir |> Array.to_list in
    let v_files = List.filter (fun f -> Filename.check_suffix f ".v") files in
    match v_files with
    | [v] ->
      let full_path = Filename.concat dir v in
      (* Strip _build/default/ and ../../ prefixes that dune adds *)
      let cleaned =
        if String.starts_with ~prefix:"_build/default/" full_path then
          String.sub full_path 15 (String.length full_path - 15)
        else if String.starts_with ~prefix:"../../" full_path then
          String.sub full_path 6 (String.length full_path - 6)
        else
          full_path
      in
      (* Resolve remaining ../ and ./ references by walking the path
         components *)
      let parts = String.split_on_char '/' cleaned in
      let rec resolve acc = function
        | [] -> List.rev acc
        | ".." :: rest ->
          (* Go up one directory by popping from accumulator *)
          ( match acc with
          | _ :: tail -> resolve tail rest
          | [] -> resolve acc rest )
        | "." :: rest -> resolve acc rest
        | part :: rest -> resolve (part :: acc) rest
      in
      let resolved = String.concat "/" (resolve [] parts) in
      (* If still absolute, make relative to current working directory *)
      if String.length resolved > 0 && resolved.[0] = '/' then
        let cwd = Sys.getcwd () in
        if String.starts_with ~prefix:(cwd ^ "/") resolved then
          String.sub
            resolved
            (String.length cwd + 1)
            (String.length resolved - String.length cwd - 1)
        else
          resolved
      else
        resolved
    | _ -> "" (* Not exactly one .v file - can't determine source uniquely *)
  with _ -> ""

(** {2 Recursive extraction in the Rocq toplevel. The vernacular command is
    \verb!Recursive Extraction! [qualid1] ... [qualidn]. Also used when
    extracting to a file with the command: \verb!Extraction "file"! [qualid1]
    ... [qualidn]} *)

(** Core of recursive extraction: extracts the given references and module
    paths, optimizes, and writes to a monolithic output file. *)
type export = {ref : GlobRef.t; name : string}

(** What the unit just printed exports, read while its naming tables are live:
    each requested constant, as spelled from where it is declared. *)
let exports refs =
  let export r =
    let base, _ = Base.Table.labels_of_ref r in
    let v = toplevel_visibility [base] in
    {ref = r; name = Base.Cpp_name.to_string (resolve_ref_name v Term r)}
  in
  List.filter_map
    (function GlobRef.ConstRef _ as r -> Some (export r) | _ -> None)
    refs

(** A full extraction, returning [read refs], which runs while the naming
    tables the unit was printed with are still live. *)
let full_extr_reading cx opaque_access f (refs, mps) read =
  init false false;
  Fun.protect
    ~finally:reset
    (fun () ->
      List.iter (fun mp -> if is_modfile mp then error_MPfile_as_mod mp true) mps;
      let core =
        optimize_struct cx (refs, mps) (mono_environment ~opaque_access refs mps)
      in
      (* A Rocq library that an earlier extraction already emitted belongs to
         that unit.  Re-emitting it here would define the same symbols a second
         time, so linking both units would fail; this unit includes that unit's
         header and drops the library from its own output.  The libraries that
         remain are claimed for this unit, for the next extraction to see. *)
      let foreign, core =
        match f with
        | None -> ([], core)
        | Some target ->
          (* Only a library from another file can be dropped.  Several modules
             of the file being compiled are routinely extracted into units of
             their own, and each of those extractions sees the same enclosing
             [MPfile]; dropping it after the first would silently emit
             nothing. *)
          let current = MPfile (Lib.library_dp ()) in
          (* A type declaration the claiming unit did not write is this
             unit's to write, if it names it. *)
          let foreign, own =
            Core_passes.Phase.partition_items
              (fun mp item ->
                (not (ModPath.equal mp current))
                && ( match Base.Table.extracted_unit_of mp with
                   | Some unit -> not (String.equal unit target)
                   | None -> false )
                &&
                match Emit.Unused_types.type_entity item with
                | Some e -> not (Base.Table.unwritten_by_claimant mp (Base.Entity_id.to_ref e))
                | None -> true )
              core
          in
          (List.map fst (Core_passes.Phase.modules foreign), own)
      in
      (* The libraries the extraction names something of, with the file
         being compiled: their declarations are the unit's API.  Any other
         library's type declarations are written where something written
         names them ({!Emit.Unused_types}). *)
      let requested =
        MPfile (Lib.library_dp ())
        :: List.map (fun r -> Base.Table.base_mp (Base.Table.modpath_of_r r)) refs
        @ List.map Base.Table.base_mp mps
      in
      let prunable mp = f <> None && not (List.exists (ModPath.equal mp) requested) in
      let unused = ref Base.Entity_id.Set.empty in
      let claim () =
        Option.iter
          (fun target ->
            List.iter
              (fun (mp, _) ->
                let unwritten =
                  List.filter
                    (fun r -> ModPath.equal (Base.Table.base_mp (Base.Table.modpath_of_r r)) mp)
                    (List.map Base.Entity_id.to_ref (Base.Entity_id.Set.elements !unused))
                in
                Base.Table.claim_extracted_unit ~unwritten mp target )
              (Core_passes.Phase.modules core) )
          f
      in
      let unit_includes =
        List.sort_uniq String.compare (List.filter_map Base.Table.extracted_unit_of foreign)
      in
      (* The headers included were written against their units' typed
         mappings: this extraction must resolve the same
         ({!Base.Mapping_interface}). *)
      Base.Mapping_interface.check unit_includes;
      warns ();
      let filenames = mono_filename f in
      ignore
        (freeze cx core
           (print_structure_to_file cx ~unit_includes ~prunable ~report_unused:(fun u -> unused := u) filenames false));
      claim ();
      Option.iter Base.Mapping_interface.record f;
      read refs )

let full_extr cx opaque_access f refs =
  full_extr_reading cx opaque_access f refs (fun _ -> ())

(** Main entry point for full library extraction. Extracts the given references
    and module paths to a single output file.

    [validate] (default [true]) claims the output filename, rejecting one that
    would escape the output directory or that an earlier extraction already
    took; trusted callers that supply an already-vetted or internal path
    (e.g. a temporary file) pass [~validate:false]. *)
let full_extraction ?(validate = true) ~opaque_access f lr =
  let cx = translation_context () in
  if validate then Option.iter Base.Table.claim_output_target f;
  full_extr cx opaque_access f (locate_ref lr)

let full_extraction_exports ?(validate = true) ~opaque_access f lr =
  let cx = translation_context () in
  if validate then Option.iter Base.Table.claim_output_target f;
  full_extr_reading cx opaque_access f (locate_ref lr) exports

(** {2 Separate extraction is similar to recursive extraction, with the output
    decomposed in many files, one per Rocq .v file} *)

(** Prints [struc], one structure per Rocq library, one file per library,
    each in a namespace of its own: [Separate Extraction]'s layout, and
    [Extraction Library]'s.  The file of a library [dry] says is rendered but
    not written. *)
let print_per_library cx ~whole_program ~dry loops (core : Core_plan.Normal_form.t) =
  let struc = Core_plan.Normal_form.structure core in
  (* Run all per-unit cleanup in [~finally] so state is reset even when the
     body aborts. *)
  Fun.protect
    ~finally:(fun () ->
      Unit_plan.Cpp_state.clear_global_method_registry ();
      Unit_plan.Cpp_state.clear_valid_output_modules ();
      Base.Common.clear_non_output_modules () )
  @@ fun () ->
  (* Descend through applications/functors to the underlying struct body,
     returning its substructure (or [] for a bare module identifier). *)
  let rec module_substructs = function
    | Core.Module.Expr.Structure {items = s; _} -> s
    | Core.Module.Expr.Apply {functor_ = me; _} -> module_substructs me
    | Core.Module.Expr.Functor {body = me; _} -> module_substructs me
    | Core.Module.Expr.Path _ -> []
  in
  warns ();
  (* Skip modules whose declarations are all custom-extracted (they would
     produce empty files containing only boilerplate headers). *)
  let decl_refs = Core_passes.Modutil.declared_refs in
  let has_real_decls sel =
    List.exists
      (fun (_, se) ->
        match se with
        | Core.Module.Structure_item.Declaration d ->
          List.exists (fun r -> not (is_any_custom r)) (decl_refs d)
        | Core.Module.Structure_item.Module _ | Core.Module.Structure_item.Module_type _ -> true )
      sel
  in
  (* Check whether a namespace name collides with any top-level declaration
     inside the module (e.g. concept OrderedType inside namespace OrderedType). *)
  let ref_label = function
    | GlobRef.ConstRef c -> Id.to_string (Constant.label c)
    | GlobRef.IndRef (ind, _) -> Id.to_string (MutInd.label ind)
    | GlobRef.ConstructRef ((ind, _), _) -> Id.to_string (MutInd.label ind)
    | GlobRef.VarRef v -> Id.to_string v
  in
  let decl_names = function
    | Core.Decl.Type_alias {entity = r; _} -> [ref_label r]
    | (Core.Decl.Value _ | Core.Decl.Recursive_group _) as d ->
      List.map (fun (fd : Core.Recursion.Definition.t) -> ref_label fd.entity) (Base.Core_util.term_defs d)
    | Core.Decl.Inductive {entity = kn; definition = (ind : Core.Inductive.t)} ->
      Array.to_list (Array.map (fun (ip : Core.Inductive.Packet.t) -> Id.to_string ip.name) ind.packets)
  in
  let ns_collides_with_decl ns sel =
    List.exists
      (fun (_, se) ->
        match se with
        | Core.Module.Structure_item.Declaration d -> List.exists (String.equal ns) (decl_names d)
        | _ -> false )
      sel
  in
  let valid_mps =
    List.filter_map (fun (mp, sel) -> if has_real_decls sel then Some mp else None) struc
  in
  Unit_plan.Cpp_state.set_valid_output_modules valid_mps;
  Base.Common.set_non_output_modules valid_mps;
  (* Build a topological position map for all extracted modules.  The struc
     list is already in topological order (each module after its dependencies).
     We use positions to prune forward includes (A includes B where B comes
     after A in topo order) which would create circular C++ #include cycles. *)
  let topo_index : (ModPath.t, int) Hashtbl.t = Hashtbl.create 64 in
  List.iteri (fun i (mp, _) -> Hashtbl.replace topo_index mp i) struc;
  let modtype_table : (ModPath.t, Core.Module.Type.t) Hashtbl.t = Hashtbl.create 16 in
  let rec collect_modtypes mp_prefix sel =
    List.iter (fun (l, se) ->
      match se with
      | Core.Module.Structure_item.Module_type mt ->
        let mt_mp = Names.ModPath.MPdot (mp_prefix, l) in
        Hashtbl.replace modtype_table mt_mp mt
      | Core.Module.Structure_item.Module m ->
        let sub_mp = Names.ModPath.MPdot (mp_prefix, l) in
        (match m.expr with
         | Core.Module.Expr.Structure {items = subs; _} -> collect_modtypes sub_mp subs
         | _ -> ())
      | _ -> ()
    ) sel
  in
  List.iter (fun (mp, sel) -> collect_modtypes mp sel) struc;
  (* The accessors a pre-scan of the whole program finds, which every unit
     starts from. *)
  let accessors = ref Unit_plan.Cpp_state.no_accessors in
  (* A value declared a function -- of no parameters, where naming it runs
     code -- is called where it is named, and has no accessor. *)
  let declared_function r ty =
    match ty with Core.Type.Arrow _ -> true | _ -> Core_to_cpp.Suspension.thunk_reason cx r <> None
  in
  let rec pre_scan_meyers_singletons ~in_template sel =
    List.iter (fun (_l, se) ->
      match se with
      | Core.Module.Structure_item.Declaration ((Core.Decl.Value _ | Core.Decl.Recursive_group _) as d) ->
        List.iter
          (fun {Core.Recursion.Definition.entity = r; type_ = ty; _} ->
            let is_function = declared_function r ty in
            (* A type class instance is written as a struct, not a value. *)
            if in_template && not is_function && not (Core_to_cpp.Instances.is_typeclass_instance ty) then
              accessors := Unit_plan.Cpp_state.add_accessor_ref !accessors r )
          (Base.Core_util.term_defs d)
      | Core.Module.Structure_item.Module m ->
        let has_params = match m.expr with
          | Core.Module.Expr.Functor _ -> true
          | _ -> false
        in
        let sub_in_template = in_template || has_params in
        let rec register_modtype_accessors modtype_table ?param_mp = function
          | Core.Module.Type.Signature {items = sig_items; _} ->
            List.iter (fun (l, specif) ->
              match specif with
              | Core.Module.Signature_item.Declaration (Core.Signature.Declaration.Value {entity = r; type_ = ty; _}) ->
                let is_function = declared_function r ty in
                if not is_function then begin
                  let lbl = Base.Table.label_of_r r in
                  accessors := Unit_plan.Cpp_state.add_accessor !accessors (Base.Table.modpath_of_r r) lbl;
                  Option.iter (fun pmp -> accessors := Unit_plan.Cpp_state.add_accessor !accessors pmp lbl) param_mp
                end
              | Core.Module.Signature_item.Module mt ->
                let sub_param_mp = match param_mp with
                  | Some pmp -> Some (Names.ModPath.MPdot (pmp, l))
                  | None -> None
                in
                register_modtype_accessors modtype_table ?param_mp:sub_param_mp mt
              | _ -> ()
            ) sig_items
          | Core.Module.Type.Functor {result = mt'; _} -> register_modtype_accessors modtype_table ?param_mp mt'
          | Core.Module.Type.Refined {base = mt'; _} -> register_modtype_accessors modtype_table ?param_mp mt'
          | Core.Module.Type.Path mp ->
            (match Hashtbl.find_opt modtype_table mp with
             | Some resolved_mt -> register_modtype_accessors modtype_table ?param_mp resolved_mt
             | None -> ())
        in
        let rec scan_functor_type_params modtype_table = function
          | Core.Module.Type.Functor {parameter = mbid; parameter_type = param_mt; result = body_mt} ->
            let param_mp = Names.ModPath.MPbound mbid in
            register_modtype_accessors modtype_table ~param_mp param_mt;
            scan_functor_type_params modtype_table body_mt
          | _ -> ()
        in
        scan_functor_type_params modtype_table m.type_;
        let subs = module_substructs m.expr in
        pre_scan_meyers_singletons ~in_template:sub_in_template subs
      | _ -> ()
    ) sel
  in
  List.iter (fun (_, sel) -> pre_scan_meyers_singletons ~in_template:false sel) struc;
  let file_namespace mp sel =
    let base = ns_of_modfile mp in
    if ns_collides_with_decl base sel then base ^ "_" else base
  in
  List.iter
    (fun (mp, sel) ->
      if is_modfile mp && has_real_decls sel then
        let ns = file_namespace mp sel in
        if not (String.equal ns (ns_of_modfile mp)) then
          Base.Common.rename_file_namespace mp ns )
    struc;
  (* A library extracted alone does not know what the initialisers of the
     libraries extracted after it read. *)
  let is_constant r ty =
    not (Base.Table.is_any_custom r || declared_function r ty || Core_to_cpp.Instances.is_typeclass_instance ty)
  in
  let initialisation = if whole_program then Some (Core_passes.Initialisation.analyse ~is_constant struc) else None in
  Option.iter
    (fun (i : Core_passes.Initialisation.t) -> Unit_plan.Cpp_state.note_constants_apart i.apart)
    initialisation;
  let read_files mp =
    Option.bind initialisation (fun (i : Core_passes.Initialisation.t) ->
        Option.flatten (ModPath.Map.find_opt mp i.read_files) )
  in
  let print earlier (mp, unit) =
    match (mp, Core_plan.Normal_form.structure unit) with
    | MPfile _, [(_, sel)] ->
      if not (has_real_decls sel) then earlier
      else begin
        let ns = file_namespace mp sel in
        (* Only include modules that are topologically earlier (i.e., come
           before the current module in the extracted structure).  Including a
           later module would create a circular C++ #include cycle. *)
        let current_idx =
          match Hashtbl.find_opt topo_index mp with
          | Some i -> i
          | None -> max_int
        in
        opened_filter :=
          (fun mp' ->
            match Hashtbl.find_opt topo_index mp' with
            | Some j -> j < current_idx
            | None -> true);
        Fun.protect ~finally:(fun () -> opened_filter := fun _ -> true) @@ fun () ->
        print_structure_to_file cx ~read_files ~separate_images:whole_program ~namespace:(Some ns) ~earlier
          (module_filename mp) (dry mp) loops unit
      end
    | _ -> assert false
  in
  (* Pre-build the method registry from the full structure so that
     cross-module method calls are recognized during per-module rendering. *)
  Unit_plan.Cpp_state.set_global_method_registry (Core_plan.Method_registry.create struc);
  (* Which values another declaration names, any unit's: a function of a
     later unit may read a value of an earlier one, which then has to be
     initialised wherever its header is included
     ({!Unit_plan.Cpp_state.read_by_a_function}). *)
  let program_reads = ref Core.Ref.Can.Set.empty in
  Core_passes.Modutil.struct_iter
    (fun d ->
      let own = List.map (fun (fd : Core.Recursion.Definition.t) -> fd.entity) (Base.Core_util.term_defs d) in
      Core_passes.Modutil.decl_iter_references
        (fun r -> if not (List.exists (Core.Ref.Can.equal r) own) then program_reads := Core.Ref.Can.Set.add r !program_reads)
        ignore ignore d)
    ignore ignore struc;
  Unit_plan.Cpp_state.note_program_reads !program_reads;
  (* Generic traversal of Core.Program.t: walks
     Core.Module.Expr.Structure/Core.Module.Expr.Functor/Core.Module.Expr.Apply
     and calls [visit ~in_struct elem] on each structure element. *)
  let iter_structure visit struc =
    let rec walk_elem ~in_struct = function
      | Core.Module.Structure_item.Module (m : Core.Module.t) -> walk_mexpr m.expr
      | se -> visit ~in_struct se
    and walk_mexpr = function
      | Core.Module.Expr.Structure {items = sel; _} ->
        List.iter (fun (_, se) -> walk_elem ~in_struct:true se) sel
      | Core.Module.Expr.Functor {body = me; _} -> walk_mexpr me
      | Core.Module.Expr.Apply {functor_ = me; _} -> walk_mexpr me
      | Core.Module.Expr.Path _ -> ()
    in
    List.iter (fun (_, sel) ->
      List.iter (fun (_, se) -> walk_elem ~in_struct:false se) sel
    ) struc
  in
  (* Pre-register enum and flat inductives, and struct-member value accessors.
     This global pass runs before any per-module output is generated, so that
     both the struct definition (Defs.h) and any cross-module match code
     (LLPrediction.h) agree on whether an inductive is flat or not. *)
  iter_structure (fun ~in_struct se ->
    match se with
    | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
      let is_mutual = Array.length ind.packets > 1 in
      Array.iteri (fun i _p ->
        let ind_ref = GlobRef.IndRef (kn, i) in
        if not (Base.Table.is_custom ind_ref) && not is_mutual then begin
          if Base.Table.is_enum_inductive_packet ind i then
            Base.Table.add_enum_inductive ind_ref;
          if Base.Table.is_flat_inductive_packet kn ind i then
            Base.Table.add_flat_inductive ind_ref
        end
      ) ind.packets
    | Core.Module.Structure_item.Declaration ((Core.Decl.Value _ | Core.Decl.Recursive_group _) as d) when in_struct ->
      List.iter
        (fun {Core.Recursion.Definition.entity = r; type_ = ty; _} ->
          if (not (declared_function r ty))
             && not (Core_to_cpp.Instances.is_typeclass_instance ty) then
            accessors := Unit_plan.Cpp_state.add_accessor !accessors (Base.Table.modpath_of_r r) (Base.Table.label_of_r r) )
        (Base.Core_util.term_defs d)
    | _ -> ()
  ) struc;
  (* Each unit is planned with what the units before it planned. *)
  ignore (List.fold_left print (Accumulated_plan.start ~accessors:!accessors) (Core_plan.Normal_form.modules core))

(** Entry point for extracting specific references to separate files. Each Rocq
    .v file gets its own C++ output file. *)
let separate_extraction ~opaque_access lr =
  let cx = translation_context () in
  init true false;
  Fun.protect ~finally:reset @@ fun () ->
  let refs, mps = locate_ref lr in
  let core =
    optimize_struct cx (refs, mps) (mono_environment ~opaque_access refs mps)
  in
  List.iter
    (function
      | MPfile _, _ -> ()
      | (MPdot _ | MPbound _), _ ->
        user_err
          (str "Separate Extraction from inside a module is not supported.") )
    (Core_passes.Phase.modules core);
  let previous = !Base.Table.separate_bake_images in
  Base.Table.separate_bake_images := true;
  Fun.protect ~finally:(fun () -> Base.Table.separate_bake_images := previous) @@ fun () ->
  freeze cx core (print_per_library cx ~whole_program:true ~dry:(fun _ -> false))

(** {2 Simple extraction in the Rocq toplevel. The vernacular command is
    \verb!Extraction! [qualid]} *)

(** Extracts a single reference or module to the Rocq toplevel output. *)
let simple_extraction ~opaque_access r =
  let cx = translation_context () in
  match locate_ref [r] with
  | ([], [mp]) as p -> full_extr cx opaque_access None p
  | [r], [] ->
    init false false;
    Fun.protect ~finally:reset (fun () ->
        let core =
          optimize_struct cx ([r], []) (mono_environment ~opaque_access [r] [])
        in
        warns ();
        if is_any_custom r then
          Feedback.msg_notice (str "/* User defined extraction */" ++ fnl ());
        ignore (freeze cx core (print_structure_to_file cx (mono_filename None) false)) )
  | _ -> assert false

(** {2 (Recursive) Extraction of a library. The vernacular command is
    \verb!(Recursive) Extraction Library! [M]} *)

(** Extracts an entire Rocq library module to separate C++ files. When
    [is_rec] is true, recursively extracts all dependencies. *)
let extraction_library ~opaque_access is_rec CAst.{loc; v = m} =
  let cx = translation_context () in
  init true true;
  Fun.protect ~finally:reset @@ fun () ->
  let dir_m =
    let q = qualid_of_ident m in
    try dirpath_of_path (Nametab.full_name_module q)
    with Not_found -> error_unknown_module ?loc q
  in
  Visit.add_mp_all (MPfile dir_m);
  let env = Global.env () in
  let l = List.rev (environment_until (Some dir_m)) in
  let select l (mp, struc) =
    if Visit.needed_mp mp then
      (mp, extract_structure opaque_access env mp (no_delta mp) ~all:true struc) :: l
    else
      l
  in
  let struc = List.fold_left select [] l in
  let core = optimize_struct cx ([], []) struc in
  (* Without [Recursive], only [m]'s own file is written; the libraries it
     depends on are rendered for what [m]'s file needs to know of them. *)
  let dry = function
    | MPfile dir -> (not is_rec) && not (DirPath.equal dir dir_m)
    | _ -> false
  in
  freeze cx core (print_per_library cx ~whole_program:false ~dry)

(* Helper to detect if we're running under dune (for test output formatting).
   When INSIDE_DUNE=1 is set in the environment, we emit machine-parseable
   structured output (CRANE_TEST:STATUS:name:file) instead of pretty messages
   with emojis. This allows run_tests.sh to parse test results reliably. *)
let is_running_in_dune () =
  try
    ignore (Sys.getenv "INSIDE_DUNE");
    true
  with Not_found -> false

(* Helper to emit structured test output for dune. Format:
   CRANE_TEST:STATUS:test_name:source_file where STATUS is one of: PASS,
   FAIL_TEST, FAIL_COMPILE, FAIL_EXTRACT This single-line format avoids the
   multi-line parsing issues we had before. *)
let emit_test_status status test_id_str source_file =
  Feedback.msg_notice
    Pp.(
      str "CRANE_TEST:"
      ++ str status
      ++ str ":"
      ++ str test_id_str
      ++ str ":"
      ++ str source_file )

(** {2 Test-suite: extraction to a temporary file + compilation} *)

(** Full extract-compile-test pipeline: extracts to C++, compiles with clang,
    optionally links and runs the [.t.cpp] test driver, and reports results. *)
let extract_and_compile ~opaque_access file l =
  (* Take the output target, rejecting one that would escape the output
     directory, before it is turned into a path. *)
  Option.iter Base.Table.claim_output_target file;
  let filename =
    match mono_filename file with
    | Some fn, _, _ ->
      let dir =
        Filename.concat
          (Filename.dirname fn)
          (Filename.remove_extension (Filename.basename fn))
      in
      Filename.concat dir (Filename.basename fn)
    | None, _, _ -> Filename.temp_file "testextraction" ".cpp"
  in
  (* Build test identifier like "nat/Nat" for display *)
  let output_name = Filename.remove_extension (Filename.basename filename) in
  let test_id =
    Pp.(str output_name ++ str "/" ++ pr_enum Libnames.pr_qualid l)
  in
  let test_id_str = Pp.string_of_ppcmds test_id in
  (* Check if we're running in dune test mode - determines output format *)
  let in_dune = is_running_in_dune () in
  (* For dune, derive the source .v file path for structured output. For
     interactive use (Proof General, VSCode), we don't need this. *)
  let source_file = if in_dune then derive_source_file filename else "" in
  (* Phase 1: Extract Rocq definitions to C++ code *)
  let extraction_ok =
    try
      (* [filename] is derived internally from the already-validated [file]. *)
      full_extraction ~validate:false ~opaque_access (Some filename) l;
      true
    with exn ->
      (* Emit structured output for dune, or pretty error for interactive use *)
      if in_dune then
        emit_test_status "FAIL_EXTRACT" test_id_str source_file
      else
        (* Report but do not raise: [CErrors.user_err] would abort the whole
           command, skipping cleanup and the final status report below, and
           making the [false] here dead. *)
        Feedback.msg_warning
          Pp.(
            test_id
            ++ spc ()
            ++ str "failed to extract:"
            ++ fnl ()
            ++ str (Printexc.to_string exn)
            ++ fnl ()
            ++ str (Printexc.get_backtrace ()) );
      false
  in
  if extraction_ok then (
    (* Phase 2: Compile the generated C++ code with clang *)
    let compilation_ok =
      try
        Toolchain.compile_cpp ~includes:[Filename.dirname filename] filename;
        true
      with
      | Toolchain.NoClangFound ->
        if in_dune then
          emit_test_status "FAIL_COMPILE" test_id_str source_file
        else
          Feedback.msg_warning
            Pp.(
              test_id ++ spc () ++ str "extracted but clang cannot be found." );
        false
      | Toolchain.ClangError (_exit_code, clang_errors) ->
        if in_dune then
          emit_test_status "FAIL_COMPILE" test_id_str source_file
        else
          Feedback.msg_warning
            ( if !Flags.quiet then
                Pp.(
                  test_id
                  ++ spc ()
                  ++ str "extracted but clang failed to compile." )
              else
                Pp.(
                  test_id
                  ++ spc ()
                  ++ str "extracted but clang failed to compile with:"
                  ++ fnl ()
                  ++ str clang_errors ) );
        false
      | exn ->
        if in_dune then
          emit_test_status "FAIL_COMPILE" test_id_str source_file
        else
          Feedback.msg_warning
            ( if !Flags.quiet then
                Pp.(
                  test_id ++ spc () ++ str "extracted but failed to compile." )
              else
                Pp.(
                  test_id
                  ++ spc ()
                  ++ str "extracted but failed to compile:"
                  ++ fnl ()
                  ++ str (Printexc.to_string exn) ) );
        false
    in
    (* Phase 3: Run test assertions (if any) embedded in the .v file *)
    let tests_ok, out =
      try
        let o = Toolchain.compile_and_test filename in
        (true, o)
      with _ -> (false, "")
    in
    let base = Filename.chop_suffix filename ".cpp" in
    (* Clean up temporary files if this was a temp extraction *)
    if not (Option.has_some file) then (
      if Sys.file_exists filename then Sys.remove filename;
      if Sys.file_exists base then Sys.remove base;
      (* The generated header sits next to the .cpp; remove it too so temp
         extractions don't leave a .h behind. *)
      let header = base ^ ".h" in
      if Sys.file_exists header then Sys.remove header );
    (* Report final status: structured for dune, pretty for interactive *)
    if compilation_ok && tests_ok then
      Feedback.msg_notice
        ( if in_dune then
            Pp.(
              str "CRANE_TEST:PASS:"
              ++ str test_id_str
              ++ str ":"
              ++ str source_file )
          else
            Pp.(
              str "✅ "
              ++ test_id
              ++ spc ()
              ++ str "successfully extracted, compiled, and all tests passed."
              ++ ( if !Flags.quiet || Option.is_empty file then
                     mt ()
                   else
                     spc () ++ str "(" ++ str filename ++ str ")" )
              ++ fnl ()
              ++ str out
              ++ fnl () ) );
    if compilation_ok && not tests_ok then
      Feedback.msg_notice
        ( if in_dune then
            Pp.(
              str "CRANE_TEST:FAIL_TEST:"
              ++ str test_id_str
              ++ str ":"
              ++ str source_file )
          else
            Pp.(
              str "❌ "
              ++ test_id
              ++ spc ()
              ++ str "extracted and compiled, but test assertions failed."
              ++ ( if !Flags.quiet || Option.is_empty file then
                     mt ()
                   else
                     spc () ++ str "(" ++ str filename ++ str ")" )
              ++ fnl () ) ) )

(** {2 Extraction of one decl to stdout} *)

(** Renders the single Core declaration [decl], of the module [mp], to C++
    output, once the unit [struc] it belongs to is planned. *)
let print_one_decl cx loops struc mp decl =
  let d = descr () in
  reset_renaming_tables ();
  let facts = Program_facts.analyze struc in
  let u = Unit_plan.Cpp_state.with_std_names {(Unit_plan.Context.detached ()) with loops = {loops with effects = facts.effects}} in
  Core_to_cpp.Lowering_state.with_unit_facts cx
    { higher_order_projections = facts.higher_order_projections;
      effects = facts.effects;
      elaborations = None;
      context = u;
      plans = Unit_plan.Cpp_state.no_plans }
  @@ fun () ->
  plan_layout cx u (Accumulated_plan.start ~accessors:Unit_plan.Cpp_state.no_accessors) struc
  @@ fun u _ (_, representation, _, _, elaborations, name_resolution) ->
  let generation = elaborate_unit cx u ~names:name_resolution ~scopes:representation.scopes elaborations in
  Core_to_cpp.Lowering_state.with_generation_plan cx generation @@ fun () ->
  end_planning ();
  let ans =
    let program = Emit.Files.generate_decl_ahead cx generation ~module_:mp decl in
    d.pp_decl cx program ~module_:mp decl
  in
  (* The one box the printers rely on: inside it every break is a newline,
     which is what turns {!Emit.Print.cut2} into the blank line between two
     declaration groups.  Everything else is {!Emit.Layout}'s to lay out. *)
  v 0 ans

(* Show the extraction of the current ongoing proof *)
let show_extraction ~pstate =
  let cx = translation_context () in
  init ~inner:true false false;
  let prf = Declare.Proof.get pstate in
  let sigma, env = Declare.Proof.get_current_context pstate in
  let trms = Proof.partial_proof prf in
  let extr_term t =
    let ast, ty = extract_constr env sigma t in
    let mp = Lib.current_mp () in
    let l = Declare.Proof.get_name pstate in
    let fake_ref = GlobRef.ConstRef (Constant.make2 mp l) in
    let decl = Core.Decl.Value {entity = fake_ref; body = ast; type_ = ty} in
    (* Frozen as extracted, with none of the Core passes, and normalized,
       as it is shown: that is what the facts about the whole program -- its
       recursion plan among them -- that lowering the term reads are
       analysed from. *)
    freeze cx
      (Core_passes.Phase.extracted [(mp, [(l, Core.Module.Structure_item.Declaration decl)])])
      (fun loops normalized ->
        let struc = Core_plan.Normal_form.structure normalized in
        match struc with
        | [(_, [(_, Core.Module.Structure_item.Declaration decl)])] -> print_one_decl cx loops struc mp decl
        | _ -> assert false )
  in
  Feedback.msg_notice (Pp.prlist_with_sep Pp.fnl extr_term trms)
