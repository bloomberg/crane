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

open Names
open ModPath
open Term
open Declarations
open Namegen
open Libobject
open Goptions
open Libnames
open Globnames
open CErrors
open Util
open Pp

module StringMap = HMap.Make (String)
module StringSet = StringMap.Set

(** Every table that records a decision about the code being generated, paired
    with a way to size it.  A table names itself here when it is created, and
    {!census} reports the lot.

    The point of measuring sizes is to find the facts that are decided while
    output is generated rather than planned before it: those are the ones a
    use rendered before the decision could not have seen.  See the census
    comparison in [extract_env.ml]. *)
let census_entries : (string * (unit -> int)) list ref = ref []

(** Enrol a table in the census under [name]. *)
let register_census name size = census_entries := (name, size) :: !census_entries

(** Every enrolled table's current size, in registration order. *)
let census () = List.rev_map (fun (name, size) -> (name, size ())) !census_entries

(** {2 Per-extraction cells}

    Every cell this module empties between extractions enrols its reset here,
    where it is defined; see {!State}. *)
let on_reset f = State.on_reset State.Extraction f

(* Create a ref-based membership set with init/add/mem interface. *)
let make_refset ~name () =
  let tbl = ref Core.Ref.User.Set.empty in
  let init () = tbl := Core.Ref.User.Set.empty in
  let add r = tbl := Core.Ref.User.Set.add r !tbl in
  let mem r = Core.Ref.User.Set.mem r !tbl in
  register_census name (fun () -> Core.Ref.User.Set.cardinal !tbl);
  on_reset init;
  (init, add, mem)

(* Create a canonical-key ref-based set (for cross-functor identity). *)
let make_refset_can ~name () =
  let tbl = ref Core.Ref.Can.Set.empty in
  let init () = tbl := Core.Ref.Can.Set.empty in
  let add r = tbl := Core.Ref.Can.Set.add r !tbl in
  let mem r = Core.Ref.Can.Set.mem r !tbl in
  register_census name (fun () -> Core.Ref.Can.Set.cardinal !tbl);
  on_reset init;
  (init, add, mem)

(** {1 Utilities about [module_path] and [kernel_names] and [global_reference]}
*)

(** Check if a kernel name occurs in a global reference (for
    inductives/constructors only). *)
let occur_kn_in_ref kn =
  let open GlobRef in
  function
    | IndRef (kn', _) | ConstructRef ((kn', _), _) -> MutInd.CanOrd.equal kn kn'
    | ConstRef _ | VarRef _ -> false

(** Return the canonical KerName representation used for declaring a global
    reference. *)
let repr_of_r =
  let open GlobRef in
  function
    | ConstRef kn -> Constant.user kn
    | IndRef (kn, _) | ConstructRef ((kn, _), _) -> MutInd.user kn
    | VarRef v -> Lib.make_kn v

(** Extract the module path from a global reference. *)
let modpath_of_r r = KerName.modpath (repr_of_r r)

(** Extract the label (final name component) from a global reference. *)
let label_of_r r = KerName.label (repr_of_r r)

(** Strip module applications to find the base module path by recursively
    unwrapping MPdot. *)
let rec base_mp = function
  | MPdot (mp, l) -> base_mp mp
  | mp -> mp

(** Check if a module path represents a top-level module file (MPfile). *)
let is_modfile = function
  | MPfile _ -> true
  | _ -> false

(** Convert a module file path to its raw capitalized string representation. *)
let raw_string_of_modfile = function
  | MPfile f ->
    String.capitalize_ascii (Id.to_string (List.hd (DirPath.repr f)))
  | _ -> assert false

(** Get the current module path during extraction from the global environment.
*)
let extraction_current_mp () =
  fst (Safe_typing.flatten_env (Global.safe_env ()))

(** Check if a module path is the toplevel (interactive) module. *)
let is_toplevel mp = ModPath.equal mp (extraction_current_mp ())

(** Check if we are currently extracting at the toplevel (either a module file
    or the interactive module). *)
let at_toplevel mp = is_modfile mp || is_toplevel mp

(** Compute the depth/length of a module path by counting MPdot constructors. *)
let mp_length mp =
  let mp0 = extraction_current_mp () in
  let rec len = function
    | mp when ModPath.equal mp mp0 -> 1
    | MPdot (mp, _) -> 1 + len mp
    | _ -> 1
  in
  len mp

(** Generate all prefix module paths of a given path, useful for finding common
    prefixes. *)
let rec prefixes_mp mp =
  match mp with
  | MPdot (mp', _) -> ModPath.Set.add mp (prefixes_mp mp')
  | _ -> ModPath.Set.singleton mp

(** Find the common module path prefix between mp0 and a list of module paths.
*)
let common_prefix_from_list mp0 mpl =
  let prefixes = prefixes_mp mp0 in
  let rec f = function
    | [] -> None
    | mp :: l -> if ModPath.Set.mem mp prefixes then Some mp else f l
  in
  f mpl

(** Split a module path into (base_mp, label_list) by recursively extracting
    labels. *)
let rec parse_labels2 ll = function
  | MPdot (mp, l) -> parse_labels2 (l :: ll) mp
  | mp -> (mp, ll)

(** Get the (base_mp, labels) pair for a global reference by decomposing its
    kernel name. *)
let labels_of_ref r =
  let mp, l = KerName.repr (repr_of_r r) in
  parse_labels2 [l] mp

(** {1 The main tables: constants, inductives, records} *)

(* The caches below are not registered with Rocq's save/undo mechanism: their
   contents are reset at each run of extraction ({!on_reset}).  The tables
   declared with [Summary.ref] are the exception. *)

(* We use [constant_body] (resp. [mutual_inductive_body]) as checksum to ensure
   that the table contents aren't outdated. *)

(** {2 Constants tables} *)

(** Generic lookup with body-checksum validation.

    Each cache entry stores the [constant_body] (or [mutual_inductive_body])
    that was current when the entry was created.  This function uses physical
    equality ([==]) to compare the stored body with the caller-provided [cb],
    which is O(1).  A mismatch means the Rocq kernel object was replaced
    (e.g. after [Reset] or re-evaluation), so the cached extraction data is
    stale and [None] is returned. *)
let lookup_with_body_check find_opt kn cb =
  match find_opt kn with
  | Some (cb0, data) when cb0 == cb -> Some data
  | _ -> None

(** Cache of expanded type definitions, keyed by constant. *)
let typedefs = ref (Cmap_env.empty : (constant_body * Core.Type.t) Cmap_env.t)

(** Initialize the typedef cache table. *)
let init_typedefs () = typedefs := Cmap_env.empty

let () = on_reset init_typedefs

(** Cache a type definition expansion for a constant, using the constant body as
    a checksum. *)
let add_typedef kn cb t = typedefs := Cmap_env.add kn (cb, t) !typedefs

(** Lookup a cached typedef, returning Some only if the constant body checksum
    matches. *)
let lookup_typedef kn cb =
  lookup_with_body_check (fun kn -> Cmap_env.find_opt kn !typedefs) kn cb

(** Like {!lookup_typedef} but without the constant-body checksum validation. *)
let lookup_typedef_unchecked kn =
  match Cmap_env.find_opt kn !typedefs with
  | Some (_, t) -> Some t
  | None -> None

(** Cache of constant type schemes, keyed by constant. *)
let cst_types = ref (Cmap_env.empty : (constant_body * Core.Schema.t) Cmap_env.t)

(** Initialize the constant type scheme cache table. *)
let init_cst_types () = cst_types := Cmap_env.empty

let () = on_reset init_cst_types

(** Cache a type scheme for a constant, using the constant body as a checksum.
*)
let add_cst_type kn cb s = cst_types := Cmap_env.add kn (cb, s) !cst_types

(** Lookup a cached constant type scheme, returning Some only if the constant
    body checksum matches. *)
let lookup_cst_type kn cb =
  lookup_with_body_check (fun kn -> Cmap_env.find_opt kn !cst_types) kn cb

(** The cached scheme of [kn], without the checksum. *)
let constant_schema kn = Option.map snd (Cmap_env.find_opt kn !cst_types)

(** {2 Inductives table} *)

(** Extracted inductives, keyed by block, each with the kernel body it was
    extracted from as a checksum. *)
let inductives =
  ref (Mindmap_env.empty : (mutual_inductive_body * Core.Inductive.t) Mindmap_env.t)

(* Every inductive added, a replacement included: what the printer asks of
   an inductive -- its kind, its fields, its constructors -- is read here,
   so emission adding one is a late decision ({!register_census}). *)
let inductives_added = ref 0

let init_inductives () =
  inductives := Mindmap_env.empty;
  inductives_added := 0

let () = on_reset init_inductives

let () = register_census "inductives" (fun () -> !inductives_added)

let add_ind kn mib core_ind =
  inductives := Mindmap_env.add kn (mib, core_ind) !inductives;
  incr inductives_added

let lookup_ind kn mib =
  match Mindmap_env.find_opt kn !inductives with
  | Some (mib0, core_ind) when mib == mib0 -> Some core_ind
  | _ -> None

(** Lookup inductive extraction info without safety checks, may raise Not_found.
*)
let unsafe_lookup_ind kn = snd (Mindmap_env.find kn !inductives)

(* Get the number of parameters (not indices) for an inductive type. Returns
   None if the inductive is not in the table. *)
let get_ind_nparams_opt kn =
  try Some (unsafe_lookup_ind kn).parameter_count with Not_found -> None

(** [type_var_of_arg t] -- the type variable [t] is, where [t] is one: a bare
    [Core.Type.Variable i], or a higher-kinded variable, which Core never writes bare but
    applied at placeholders ([E _]) and which is still that variable. *)
let rec type_var_of_arg = function
  | Core.Type.Variable {variable = i; _} -> Some i
  | Core.Type.Variable_app {head = i; arguments = pl} ->
    let rec is_placeholder = function
      | Core.Type.Unknown -> true
      | Core.Type.Meta {contents = Some t} -> is_placeholder t
      | _ -> false
    in
    if List.for_all is_placeholder pl then Some i else None
  | Core.Type.Meta {contents = Some t} -> type_var_of_arg t
  | _ -> None

(** [packet_is_non_uniform p] holds when the inductive packet [p] is nested:
    some constructor field mentions the very same packet at instantiated
    parameters, as in [NS : nest (A * A) -> nest A].  Such a type cannot be a
    C++ template — instantiating it would recurse forever — so its parameters
    are erased to [std::any].  Self-reference is recognised by physical
    equality of the packet, since all packets come from the same table. *)
let packet_is_non_uniform (p : Core.Inductive.Packet.t) =
  let nvars = List.length p.Core.Inductive.Packet.type_variables in
  let is_identity_args args =
    List.length args = nvars
    && List.for_all2
         (fun k a -> type_var_of_arg a = Some k)
         (List.init nvars (fun k -> k + 1))
         args
  in
  let is_self kn' j =
    try
      let p' = (unsafe_lookup_ind kn').Core.Inductive.packets.(j) in
      p' == p
      || (Names.Id.equal p'.Core.Inductive.Packet.name p.Core.Inductive.Packet.name
         && List.length p'.Core.Inductive.Packet.signature = List.length p.Core.Inductive.Packet.signature
         && List.length p'.Core.Inductive.Packet.type_variables = nvars)
    with _ -> false
  in
  let rec nested ty =
    match ty with
    | Core.Type.Global_app {head = Names.GlobRef.IndRef (kn', j); type_arguments = args; _} when is_self kn' j ->
      (not (is_identity_args args)) || List.exists nested args
    | Core.Type.Global_app {type_arguments = args; _} -> List.exists nested args
    | Core.Type.Arrow {parameter = a; result = b} -> nested a || nested b
    | Core.Type.Meta {contents = Some t} -> nested t
    | _ -> false
  in
  nvars > 0
  && Array.exists (fun fields -> List.exists nested fields) p.Core.Inductive.Packet.constructor_argument_types

(* A non-uniform packet keeps no template parameters ({!packet_is_non_uniform}). *)
let ind_param_vars (ind : Core.Inductive.t) (p : Core.Inductive.Packet.t) =
  if packet_is_non_uniform p then ([], 0) else
  let sign_len = List.length p.Core.Inductive.Packet.signature in
  let nparams = min ind.Core.Inductive.parameter_count sign_len in
  let param_sign = List.firstn nparams p.Core.Inductive.Packet.signature in
  let num_param_vars =
    List.length (List.filter (fun x -> x == Core.Signature.Argument.Runtime) param_sign)
  in
  (List.firstn num_param_vars p.Core.Inductive.Packet.type_variables, num_param_vars)

(* Get the number of parameter type vars for an inductive (via signature). *)
let get_ind_num_param_vars_opt kn =
  try
    let ind = unsafe_lookup_ind kn in
    let (_, n) = ind_param_vars ind ind.packets.(0) in
    Some n
  with Not_found | Invalid_argument _ -> None

(* Each extracted inductive's kind: record, class, coinductive, ... *)
let inductive_kinds = ref (Mindmap_env.empty : Core.Inductive.Kind.t Mindmap_env.t)

let init_inductive_kinds () = inductive_kinds := Mindmap_env.empty

let () = on_reset init_inductive_kinds

let add_inductive_kind kn k =
  inductive_kinds := Mindmap_env.add kn k !inductive_kinds

(** The recorded kind of the inductive [r] belongs to, if any.  Every question
    about an inductive's kind goes through here, so none of them can disagree
    about which references even have one. *)
let inductive_kind_of r =
  let open GlobRef in
  match r with
  | ConstructRef ((kn, _), _) | IndRef (kn, _) ->
    Mindmap_env.find_opt kn !inductive_kinds
  | ConstRef _ | VarRef _ -> None

(* A definition's Core type, keyed by the definition: measured over the test
   corpus, every definition registered under two names -- a module alias, an
   [Include] -- registers the same type under each, up to the names of the
   definitions it mentions. *)
(* Registered while the program is extracted, a type may share cells with
   the program's annotations; freezing the program freezes it with them. *)
type registered =
  | Extracted_type of Core.Type.extracted
  | Frozen_type of Core.Type.t

let glob_tys : registered Core.Ref.Can.Map.t ref = Summary.ref Core.Ref.Can.Map.empty ~name:"GlobalDefTypes"

let init_glob_tys () = glob_tys := Core.Ref.Can.Map.empty

let () = on_reset init_glob_tys

let add_type id ty = glob_tys := Core.Ref.Can.Map.add id (Extracted_type ty) !glob_tys

(* The index of the frozen program being lowered, while it is
   ({!with_frozen_index}). *)
let frozen_index : Core.Type.t Core.Ref.Can.Map.t option ref = ref None

let with_frozen_index types f =
  let saved = !frozen_index in
  frozen_index := Some types;
  Fun.protect ~finally:(fun () -> frozen_index := saved) f

let find_type id =
  match Option.bind !frozen_index (Core.Ref.Can.Map.find_opt id) with
  | Some t -> t
  | None ->
  match Core.Ref.Can.Map.find id !glob_tys with
  | Frozen_type t -> t
  | Extracted_type _ ->
    CErrors.anomaly
      Pp.(str "Crane: the type of " ++ Printer.pr_global id ++ str " was read as frozen before it was frozen.")

let find_extracted_type id =
  match Core.Ref.Can.Map.find id !glob_tys with
  | Extracted_type t -> t
  | Frozen_type t -> Core.Widen.type_ t

type 'a type_reader = { read : 'p. 'p Core.Type.at -> 'a }

let inspect_type id {read} =
  match Option.bind !frozen_index (Core.Ref.Can.Map.find_opt id) with
  | Some t -> read t
  | None ->
  match Core.Ref.Can.Map.find id !glob_tys with
  | Extracted_type t -> read t
  | Frozen_type t -> read t

let add_frozen_type id ty = glob_tys := Core.Ref.Can.Map.add id (Frozen_type ty) !glob_tys

let freeze_types f =
  glob_tys := Core.Ref.Can.Map.map (function Extracted_type t -> Frozen_type (f t) | r -> r) !glob_tys;
  Core.Ref.Can.Map.filter_map (fun _ -> function Frozen_type t -> Some t | Extracted_type _ -> None) !glob_tys

type retyping = {
  global : 'p. GlobRef.t -> 'p Core.Type.at -> 'p Core.Type.at;
  alias : Core.Type.t -> Core.Type.t;
  inductive : MutInd.t -> Core.Inductive.t -> Core.Inductive.t;
  kind : MutInd.t -> Core.Inductive.Kind.t -> Core.Inductive.Kind.t;
}

let retype_declarations {global; alias; inductive; kind} =
  glob_tys :=
    Core.Ref.Can.Map.mapi
      (fun r -> function Extracted_type t -> Extracted_type (global r t) | Frozen_type t -> Frozen_type (global r t))
      !glob_tys;
  typedefs := Cmap_env.map (fun (cb, t) -> (cb, alias t)) !typedefs;
  inductives := Mindmap_env.mapi (fun kn (mib, d) -> (mib, inductive kn d)) !inductives;
  inductive_kinds := Mindmap_env.mapi kind !inductive_kinds

(* The custom extraction mappings, by global; declared here, ahead of their
   commands, because whether a class is kept depends on them.  A mapping is
   about a definition, so it is keyed by the canonical name: a reference
   through a module alias -- [NN.max] for [Module NN := BinNat.N] -- is
   [N.max] mapped. *)
(** What a command other than a typed mapping records of a global. *)
type custom =
  | Monad_spelling of string  (** [Crane Extract Monad]: the monad's C++ spelling *)
  | Skipped  (** [Crane Extract Skip]: nothing of it is written *)
  | Void_ghost  (** the ghost term of a [Crane Extract Void]: nothing of it is written *)

let customs : custom Core.Ref.Can.Map.t ref = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneExtrCustom"

(* A custom's replacement text: a skipped global's is empty, so a call to it
   is its arguments ({!Cpp_ir.Foreign_template}). *)
let custom_text = function Monad_spelling s -> s | Skipped | Void_ghost -> ""

let custom_text_opt r = Option.map custom_text (Core.Ref.Can.Map.find_opt r !customs)

(** A class declared as one method's type -- [Class MonadIter M := iter :
    forall R I, ...] -- whose dictionary is that method: such a class is kept
    as a record class with one field.  Only where every parameter is a type
    or a type constructor, whose type is a closed arity: a category's
    [Id_ {obj} (C : obj -> obj -> Type)] ranges over a family indexed by
    another parameter, and stays the type it is declared as.  Nor a mapped
    class. *)
let singleton_class_method r =
  match r with
  | GlobRef.ConstRef _ when not (Core.Ref.Can.Map.mem r !customs || Mapping_plan.is_mapped r) -> (
    let closed_arity decl =
      let t = Context.Rel.Declaration.get_type decl in
      Term.isArity t && Vars.closed0 t
    in
    match Typeclasses.class_info (Global.env ()) r with
    | Some {Typeclasses.cl_impl; cl_context; cl_projs = [{Typeclasses.meth_const = Some c; _}]; _}
      when GlobRef.CanOrd.equal cl_impl r && List.for_all closed_arity cl_context ->
      Some (GlobRef.ConstRef c)
    | _ -> None )
  | _ -> None

(* The singleton class whose method [m] is, read off the dictionary its
   projection takes first. *)
let singleton_method_class m =
  let rec first = function
    | Core.Type.Arrow {parameter = Core.Type.Erased _; result = b} -> first b
    | Core.Type.Arrow {parameter = Core.Type.Global_app {head = c; _}; _} -> (
      match singleton_class_method c with
      | Some m' when GlobRef.CanOrd.equal m m' -> Some c
      | _ -> None )
    | Core.Type.Meta {contents = Some t} -> first t
    | _ -> None
  in
  match inspect_type m {read = first} with exception Not_found -> None | c -> c

(* The singleton class [r] is an instance of, if it is one: read off [r]'s
   type, as for any instance, and not off the instance table -- an instance
   declared inside a closed module is no longer loaded.  [env] is the one
   [r] is extracted in: a functor body's constants are in no other. *)
let singleton_instance_class ?(env = Global.env ()) r =
  match r with
  | GlobRef.ConstRef c when Environ.mem_constant c env -> (
    let ty, _ = Typeops.type_of_global_in_context env r in
    let _, concl = Term.decompose_prod ty in
    match Constr.kind (fst (Constr.decompose_app concl)) with
    | Constr.Const (c, _) when singleton_class_method (GlobRef.ConstRef c) <> None ->
      Some (GlobRef.ConstRef c)
    | _ -> None )
  | _ -> None

(** Whether [r] builds an instance of some class -- record or singleton,
    kept or skipped -- read off its Rocq type: once its arguments are applied,
    the head of what it returns is a class. *)
let builds_instance ?(env = Global.env ()) r =
  match r with
  | GlobRef.ConstRef c when Environ.mem_constant c env -> (
    let ty, _ = Typeops.type_of_global_in_context env r in
    let _, concl = Term.decompose_prod ty in
    match Constr.kind (fst (Constr.decompose_app concl)) with
    | Constr.Const (c, _) -> Typeclasses.is_class (Global.env ()) (GlobRef.ConstRef c)
    | Constr.Ind (i, _) -> Typeclasses.is_class (Global.env ()) (GlobRef.IndRef i)
    | _ -> false )
  | _ -> false

(** A singleton class seen as the record class it stands for: its
    parameters, the higher-kinded ones among them with their arities, and
    its one field -- the method, typed as its projection is past the
    dictionary, which numbers the class's parameters first, with the
    method's own quantifiers erased as a record class's field has them (an
    instance method takes them back from the projection). *)
type singleton_shape = {
  vars : Id.t list;
  hkt : (int * int) list;
  field : GlobRef.t * Core.Type.t;
}

let singleton_shape r =
  match (singleton_class_method r, Typeclasses.class_info (Global.env ()) r) with
  | Some m, Some cl -> (
    (* A parameter that is a type, or a type constructor of some arity. *)
    let arity t =
      let ctx, concl = Term.decompose_prod_decls t in
      match Constr.kind concl with Constr.Sort _ -> Some (List.length ctx) | _ -> None
    in
    let params =
      List.filter_map
        (fun d ->
          Option.map
            (fun a -> (Context.Rel.Declaration.get_name d, a))
            (arity (Context.Rel.Declaration.get_type d)))
        (List.rev cl.Typeclasses.cl_context)
    in
    let vars =
      List.mapi
        (fun i (n, _) ->
          match n with Name id -> id | Anonymous -> Id.of_string ("T" ^ string_of_int (i + 1)))
        params
    in
    let hkt = List.concat (List.mapi (fun i (_, a) -> if a > 0 then [(i, a)] else []) params) in
    let rec past_dictionary = function
      | Core.Type.Arrow {parameter = Core.Type.Global_app {head = c; _};
                         result = rest} when GlobRef.CanOrd.equal c r -> Some rest
      | Core.Type.Arrow {result = rest; _} -> past_dictionary rest
      | _ -> None
    in
    let n = List.length vars in
    let rec erase_own = function
      | Core.Type.Variable {variable = i; _} when i > n -> Core.Type.Unknown
      | Core.Type.Variable_app {head = i; _} when i > n -> Core.Type.Unknown
      | Core.Type.Variable_app {head = i; arguments = ts} ->
        Core.Type.Variable_app {head = i; arguments = List.map erase_own ts}
      | Core.Type.Arrow {parameter = a; result = b} -> Core.Type.Arrow {parameter = erase_own a; result = erase_own b}
      | Core.Type.Global_app {head = g; type_arguments = ts; index_arguments = es} ->
        Core.Type.Global_app {head = g; type_arguments = List.map erase_own ts; index_arguments = es}
      | Core.Type.Meta {contents = Some t} -> erase_own t
      | t -> t
    in
    match find_type m with
    | exception Not_found -> None
    | ty ->
      Option.map
        (fun fty -> {vars; hkt; field = (m, erase_own fty)})
        (past_dictionary ty) )
  | _ -> None

(** Whether a global reference names a type class.  Defined here, with the
    other kind queries, because the higher-kinded parameter table below is
    restricted by it. *)
let is_typeclass r =
  (match inductive_kind_of r with Some (Core.Inductive.Kind.Type_class _) -> true | _ -> false)
  || singleton_class_method r <> None

let is_coinductive r =
  match inductive_kind_of r with Some Core.Inductive.Kind.Coinductive -> true | _ -> false

let has_any_coinductive () =
  Mindmap_env.exists (fun _ kind -> kind == Core.Inductive.Kind.Coinductive) !inductive_kinds

(** {2 Header requirements} *)

type header = Standard of string | Runtime of string

(* During an IR check, observe which headers the printers use and compare
   that set with the requirements derived from the generated program. *)
let header_observations : (header list ref) option ref = ref None

let with_header_observations f =
  if not (Probe.checking ()) then f (fun () -> [])
  else
    let observed = ref [] in
    State.bind header_observations (Some observed) (fun () -> f (fun () -> !observed))

let written_needs_header header =
  match !header_observations with
  | Some observed when not (List.mem header !observed) -> observed := header :: !observed
  | _ -> ()

let check_written_headers ~required ~observed =
  match List.filter (fun h -> not (List.mem h required)) observed with
  | [] -> ()
  | missing ->
    CErrors.user_err
      Pp.(
        str "Crane: the files write what needs "
        ++ prlist_with_sep pr_comma
             (function Standard h -> str ("<" ^ h ^ ">") | Runtime h -> str h)
             missing
        ++ str ", which no declaration generated ahead of them demanded.")

(* The named runtime demands.  Standard-library headers are demanded by
   their own names; these are the rest. *)

(* The [crane_erase_fn] runtime helper adapts a concrete callable to the erased
   [std::function<std::any(std::any...)>] representation. *)
let erase_fn_header = Runtime "erase_fn"

(* Arena-mode codegen emits [crane::arena_alloc], from [arena.h]. *)
let arena_header = Runtime "arena"

(* [crane::small_vector], from [small_vector.h], is the small-buffer-optimized
   worklist used by the iterative destructor drain. *)
let small_vector_header = Runtime "small_vector"

(* Reified [ITree<R>] types in the output need [crane_itree.h]. *)
let itree_header = Runtime "itree_header"

(** Check if a Core type is a coinductive type by inspecting its global
    reference. *)
let is_coinductive_type = function
  | Core.Type.Global_app {head = r; _} -> is_coinductive r
  | _ -> false

(** The fields of a record or type class, each paired with its Core type, in
    declaration order.  Prefer this to zipping {!get_record_fields} against
    {!record_field_types}: the latter is read straight off [constructor_argument_types] and still
    holds the implicit arguments field selection dropped, so the two lists can
    differ in length and the pairing is then lost. *)
let get_record_field_bindings r =
  match inductive_kind_of r with
  | Some (Core.Inductive.Kind.Record f | Core.Inductive.Kind.Type_class f) -> f
  | _ -> (
    match singleton_shape r with
    | Some {field = m, ty; _} -> [{Core.Record.Field.projection = Some m; type_ = ty}]
    | None -> [] )

(** The field references of a record or type class.  Anything else has none:
    {!record_fields_of_type} asks this of whatever a [Core.Type.Global_app] carries, and an
    Core type may perfectly well be headed by a constant. *)
let get_record_fields r =
  List.map (fun (f : Core.Record.Field.t) -> f.projection) (get_record_field_bindings r)

(** {!get_record_field_bindings} for a record named by a Core type. *)
let record_field_bindings_of_type = function
  | Core.Type.Global_app {head = r; _} -> get_record_field_bindings r
  | _ -> []

(** Get record fields from a Core type, filtering by extracting from Core.Type.Global_app. *)
let record_fields_of_type = function
  | Core.Type.Global_app {head = r; _} -> get_record_fields r
  | _ -> []

(** Get the Core types of record/typeclass fields in order, with parameter
    substitution applied. *)
let record_field_types r =
  let open GlobRef in
  match r with
  | IndRef (kn, i) | ConstructRef ((kn, i), _) ->
    ( try
        let ind = unsafe_lookup_ind kn in
        let packet = ind.packets.(i) in
        (* For records/typeclasses, there's one constructor and constructor_argument_types.(0)
           contains the field types as a list *)
        if Array.length packet.constructor_argument_types > 0 then
          packet.constructor_argument_types.(0)
        else
          []
      with Not_found | Invalid_argument _ -> [] )
  | _ -> (match singleton_shape r with Some {field = _, ty; _} -> [ty] | None -> [])

(** Get the type variable names (type_variables) for an inductive, including promoted
    carriers for dependent records. *)
let get_ind_ip_vars r =
  let open GlobRef in
  match r with
  | IndRef (kn, i) | ConstructRef ((kn, i), _) ->
    ( try
        let ind = unsafe_lookup_ind kn in
        ind.packets.(i).type_variables
      with Not_found | Invalid_argument _ -> [] )
  | _ -> (match singleton_shape r with Some s -> s.vars | None -> [])

(** How many constructors an inductive's [i]th packet has.  [None] when the
    inductive is not in the table. *)
let get_ind_nb_ctors_opt kn i =
  try Some (Array.length (unsafe_lookup_ind kn).packets.(i).Core.Inductive.Packet.constructor_argument_types)
  with Not_found | Invalid_argument _ -> None

(** Count the number of kept (non-erased) fields in an inductive's signature, i.e.
    real type parameters. *)
let get_ind_nb_sign_keeps r =
  let open GlobRef in
  match r with
  | IndRef (kn, i) | ConstructRef ((kn, i), _) ->
    ( try
        let ind = unsafe_lookup_ind kn in
        List.length
          (List.filter (fun x -> x == Core.Signature.Argument.Runtime) ind.packets.(i).signature)
      with Not_found | Invalid_argument _ -> 0 )
  | _ -> (match singleton_shape r with Some s -> List.length s.vars | None -> 0)

(** {2 Higher-kinded class parameters}

    A type class may be parameterised by a type CONSTRUCTOR rather than a type:
    [Class Mon (M : Type -> Type)].  Such a parameter cannot become a C++
    template type parameter, because [M A] is not a type C++ can form from a
    [typename M].  Instead it is demoted to an ASSOCIATED TYPE of the instance
    ([typename I::M]) — the very representation promoted [Type]-valued record
    fields already use.  Extraction records the positions of these parameters
    (0-based among the [Core.Signature.Argument.Runtime] entries of [signature]) here; the concept, instance
    and wrapper generators in {!Core_to_cpp.Lower_decl} consult them to move the parameter
    from the template-parameter list to the associated-type requirements. *)

let hkt_params_table = ref (Core.Ref.User.Map.empty : (int * int) list Core.Ref.User.Map.t)

let add_ind_hkt_params r positions =
  if positions <> [] then
    hkt_params_table := Core.Ref.User.Map.add r positions !hkt_params_table

let () = on_reset (fun () -> hkt_params_table := Core.Ref.User.Map.empty)

(** Positions (0-based among the [Core.Signature.Argument.Runtime] type parameters) of [r]'s parameters
    that are type constructors, each with its arity.  Empty for everything
    else. *)
let get_ind_hkt_params_arities r =
  let open GlobRef in
  let r = match r with ConstructRef (ip, _) -> IndRef ip | r -> r in
  (* Only a CLASS has an associated type to demote the parameter into: a
     plain record is a value, and its parameter is the carrier already
     applied -- [FnD<std::optional<std::any>>], not [FnD<std::optional>].
     Extraction records the positions before the kind is known, so the
     restriction is made here -- the one place every consumer reads them. *)
  if not (is_typeclass r) then []
  else
    match singleton_shape r with
    | Some s -> s.hkt
    | None -> ( try Core.Ref.User.Map.find r !hkt_params_table with Not_found -> [] )

(** Positions (0-based among the [Core.Signature.Argument.Runtime] type parameters) of a plain
    record's parameters that are type constructors.  Its struct declares
    each a plain [typename], given the carrier at the erased element and
    read at an element through [crane::rebind_t]
    ({!Core_to_cpp.Records.gen_record_cpp}). *)
let get_record_constructor_params r =
  match inductive_kind_of r with
  | Some (Core.Inductive.Kind.Record _) ->
    List.map fst (try Core.Ref.User.Map.find r !hkt_params_table with Not_found -> [])
  | _ -> []

(** Positions (0-based among the [Core.Signature.Argument.Runtime] type parameters) of [r]'s parameters
    that are type constructors. Empty for everything else. *)
let get_ind_hkt_params r = List.map fst (get_ind_hkt_params_arities r)

(** Arity of [r]'s type-constructor parameter at position [i], or [0] when
    that parameter is an ordinary type. *)
let get_ind_hkt_arity r i =
  try List.assoc i (get_ind_hkt_params_arities r) with Not_found -> 0

(** True when parameter [i] (0-based among the [Core.Signature.Argument.Runtime] parameters) of [r] is a
    type constructor, and therefore an associated type in C++. *)
let is_hkt_param r i = List.mem i (get_ind_hkt_params r)

(** Number of [r]'s type parameters that stay real C++ template parameters —
    the [Core.Signature.Argument.Runtime] count minus the higher-kinded ones. *)
let get_ind_nb_tparams r =
  get_ind_nb_sign_keeps r - List.length (get_ind_hkt_params r)

(** Drop the entries of [args] sitting at [r]'s higher-kinded parameter
    positions.  Used wherever a class's type arguments are re-emitted as
    concept arguments ([C<_tcI0, T1>]), which no longer include them. *)
let drop_hkt_args r args =
  match get_ind_hkt_params r with
  | [] -> args
  | hkt -> List.filteri (fun i _ -> not (List.mem i hkt)) args

(** Arity of an extracted type-scheme constant — the number of type parameters
    of [Definition Opt (A : Type) := option A].  Recorded by extraction so that
    a class's type-constructor argument can be applied to the right number of
    erased arguments ([Opt<std::any>]) when it becomes an associated type. *)

let type_scheme_arities = ref (Core.Ref.Can.Map.empty : int Core.Ref.Can.Map.t)

let add_type_scheme_arity r n =
  if n > 0 then type_scheme_arities := Core.Ref.Can.Map.add r n !type_scheme_arities

let () = on_reset (fun () -> type_scheme_arities := Core.Ref.Can.Map.empty)

let get_type_scheme_arity r =
  try Core.Ref.Can.Map.find r !type_scheme_arities with Not_found -> 0

let get_ctor_ip_types_opt r =
  let open GlobRef in
  match r with
  | ConstructRef ((kn, i), j) ->
    ( try
        let ind = unsafe_lookup_ind kn in
        Some ind.packets.(i).constructor_argument_types.(j - 1)
      with Not_found | Invalid_argument _ -> None )
  | _ -> None

(** [is_non_uniform_inductive r] holds when the inductive [r] is nested
    (non-uniform): a constructor field mentions the inductive itself at
    instantiated parameters rather than at its own parameters, as in
    [Inductive nest A := NZ : A -> nest A | NS : nest (A * A) -> nest A].
    A function recursing over such a type is polymorphically recursive, so
    its self-call cannot reuse the enclosing template arguments. *)
let is_non_uniform_inductive r =
  let open GlobRef in
  match r with
  | IndRef (kn, i) ->
    ( try
        let ind = unsafe_lookup_ind kn in
        let packet = ind.packets.(i) in
        let nvars = List.length packet.type_variables in
        let is_identity_args args =
          List.length args = nvars
          && List.for_all2
               (fun k a -> type_var_of_arg a = Some k)
               (List.init nvars (fun k -> k + 1))
               args
        in
        let rec is_nested ty =
          match ty with
          | Core.Type.Global_app {head = IndRef (kn', _); type_arguments = args; _}
            when MutInd.CanOrd.equal kn' kn ->
            (not (is_identity_args args)) || List.exists is_nested args
          | Core.Type.Global_app {type_arguments = args; _} -> List.exists is_nested args
          | Core.Type.Arrow {parameter = a; result = b} -> is_nested a || is_nested b
          | Core.Type.Meta {contents = Some t} -> is_nested t
          | _ -> false
        in
        Array.exists
          (fun fields -> List.exists is_nested fields)
          packet.constructor_argument_types
      with Not_found | Invalid_argument _ -> false )
  | _ -> false

(** Get the number of C++ parameter type variables for the inductive
    containing [r].  Only [Core.Signature.Argument.Runtime] entries in the PARAMETER portion of
    [signature] (first [parameter_count] positions) are counted — type indices
    are excluded.  Mirrors the [param_vars] computation in
    [gen_ind_header_v2].  Returns 0 on lookup failure. *)
let get_ctor_num_param_vars r =
  let open GlobRef in
  match r with
  | ConstructRef ((kn, i), _) ->
    ( try
        let ind = unsafe_lookup_ind kn in
        let p = ind.packets.(i) in
        let param_sign = List.firstn ind.parameter_count p.signature in
        List.length (List.filter (fun x -> x == Core.Signature.Argument.Runtime) param_sign)
      with Not_found | Invalid_argument _ -> 0 )
  | _ -> 0


let is_typeclass_type = function
  | Core.Type.Global_app {head = r; _} -> is_typeclass r
  | _ -> false

(** {2 Flat inductives table} *)

let (_, add_flat_inductive, is_flat_inductive_registered) =
  make_refset_can ~name:"flat_inductives" ()

(** {2 Higher-kinded inductive parameters} *)

(* What each template parameter of a generated inductive or alias is lives in
   {!Cpp_ir.Tparam_kinds}, below this module so that {!Emit.Leaf_plan} can read it;
   these are its entry points for the rest of the plugin. *)
let () = on_reset Cpp_ir.Tparam_kinds.reset

let () =
  List.iter
    (fun (name, _) ->
      register_census name (fun () ->
          List.assoc name (Cpp_ir.Tparam_kinds.sizes ()) ) )
    (Cpp_ir.Tparam_kinds.sizes ())

let hkt_ind_param_arity = Cpp_ir.Tparam_kinds.template_template_arity

let is_hkt_ind_param r i = hkt_ind_param_arity r i <> None

let is_family_ind_param = Cpp_ir.Tparam_kinds.is_family

let is_phantom_type_param = Cpp_ir.Tparam_kinds.is_phantom

(** Check whether [ty] mentions the inductive [kn] (optionally restricted to a
    specific packet index [packet_idx]), either directly or nested inside type
    arguments (e.g. [list (tree A)] counts for [tree]).
    @param packet_idx  when given, only an occurrence of this exact packet
      (not just any packet of the same mutual block [kn]) counts
    @param descend_arr  whether to also look inside function-type arrows *)
let rec type_mentions_kn ?packet_idx ~descend_arr kn ty =
  let mentions = type_mentions_kn ?packet_idx ~descend_arr kn in
  match ty with
  | Core.Type.Global_app {head = GlobRef.IndRef (kn2, j); type_arguments = args; _} ->
    ( MutInd.CanOrd.equal kn kn2
      && (match packet_idx with None -> true | Some i -> j = i) )
    || List.exists mentions args
  | Core.Type.Global_app {type_arguments = args; _} -> List.exists mentions args
  | Core.Type.Arrow {parameter = a; result = b} when descend_arr -> mentions a || mentions b
  | Core.Type.Meta { contents = Some t } -> mentions t
  | _ -> false

(** {2 Enum inductives table} *)

let (_, add_enum_inductive, is_enum_inductive_registered) =
  make_refset ~name:"enum_inductives" ()

(** Check if an inductive packet qualifies as an enum: all constructors nullary,
    no kept type parameters, at least one constructor. *)
let is_enum_inductive_packet (ind : Core.Inductive.t) i =
  let p = ind.packets.(i) in
  let all_nullary = Array.for_all (fun tys_list -> tys_list = []) p.constructor_argument_types in
  let (_, num_param_vars) = ind_param_vars ind p in
  all_nullary && num_param_vars = 0 && Array.length p.constructor_argument_types > 0

let is_enum_inductive r =
  if is_enum_inductive_registered r then true
  else match r with
  | GlobRef.IndRef (kn, i) ->
    ( try
        let ind = snd (Mindmap_env.find kn !inductives) in
        Array.length ind.packets = 1 && is_enum_inductive_packet ind i
      with Not_found | Invalid_argument _ -> false )
  | _ -> false

(** Check if the inductive referred to by [r] has any constructor field
    whose ip_type refers back to the same MutInd, either directly or
    nested inside type arguments (e.g. [list (tree A)] counts for [tree]).
    This detects self-referencing (recursive) fields that are stored
    as [shared_ptr] in the C++ struct.  Returns [false] if the inductive
    is not found in the extraction tables. *)
let has_recursive_fields r =
  match r with
  | GlobRef.IndRef (kn, i) ->
    ( try
        let ind = snd (Mindmap_env.find kn !inductives) in
        let packet = ind.packets.(i) in
        Array.exists
          (List.exists (type_mentions_kn ~descend_arr:true kn))
          packet.constructor_argument_types
      with Not_found | Invalid_argument _ -> false )
  | _ -> false

(** Check whether an inductive type has dependent parameters — i.e., the type
    of some parameter references an earlier parameter (via de Bruijn index).
    For example, [sigT (A : Type) (P : A -> Type)] has a dependent second
    parameter because [P]'s type mentions [A].  [prod (A B : Type)] does not.
    Returns [true] if any parameter depends on an earlier one, and [false]
    for an inductive the global environment does not hold (one declared in
    a functor parameter's signature). *)
let has_dependent_params r =
  match r with
  | GlobRef.IndRef (kn, _) when Environ.mem_mind kn (Global.env ()) ->
    let mib = Global.lookup_mind kn in
    List.exists
      (function
        | Context.Rel.Declaration.LocalAssum (_, ty) -> not (Vars.closed0 ty)
        | Context.Rel.Declaration.LocalDef (_, body, ty) ->
          not (Vars.closed0 ty) || not (Vars.closed0 body))
      mib.mind_params_ctxt
  | _ -> false

let {Goptions.get = std_lib} =
  declare_string_option_and_ref ~key:["Crane"; "StdLib"] ~value:"std" ()

(** The constructor names of packet [i] of the extracted inductive [kn], in
    declaration order, if it has been extracted. *)
let ind_consnames kn i =
  try Some (unsafe_lookup_ind kn).packets.(i).constructor_names
  with Not_found | Invalid_argument _ -> None

(** {2 Sigma assertion table} *)

type sigma_assertion =
  | AssertExpr of
      string (* translatable: C++ expression template, %0 = param name *)
  | AssertComment of string (* untranslatable: Rocq predicate as comment *)

(* Maps function GlobRef to list of (param_index, assertion) *)
let sigma_assertions : (int * sigma_assertion) list Core.Ref.Can.Map.t ref =
  ref Core.Ref.Can.Map.empty

(** Initialize the sigma type assertion table. *)
let init_sigma_assertions () = sigma_assertions := Core.Ref.Can.Map.empty

let () = on_reset init_sigma_assertions

(** Record a sigma type assertion for a function parameter at the given index.
*)
let add_sigma_assertion r idx a =
  let existing =
    match Core.Ref.Can.Map.find_opt r !sigma_assertions with
    | Some l -> l
    | None -> []
  in
  (* A definition reached under two names -- [Nat] and [Module X :=
     PeanoNat.Nat] -- is extracted under each, and states the same
     precondition each time: it is recorded once. *)
  if not (List.mem (idx, a) existing) then
    sigma_assertions := Core.Ref.Can.Map.add r ((idx, a) :: existing) !sigma_assertions

(** Retrieve all sigma type assertions for a given function reference. *)
let get_sigma_assertions r =
  match Core.Ref.Can.Map.find_opt r !sigma_assertions with
  | Some l -> l
  | None -> []

(** {2 Recursors table} *)

(* NB: here we can use the equivalence between canonical and user constant
   names. *)

let recursors = ref KerName.Set.empty

let init_recursors () = recursors := KerName.Set.empty

let () = on_reset init_recursors

(** Registers the [_rec] and [_rect] recursors for all packets of an inductive
    type. *)
let add_recursors env ind =
  let kn = MutInd.canonical ind in
  let mk_kn id = KerName.make (KerName.modpath kn) id in
  let mib = Environ.lookup_mind ind env in
  Array.iter
    (fun mip ->
      let id = mip.mind_typename in
      let kn_rec = mk_kn (Nameops.add_suffix id "_rec")
      and kn_rect = mk_kn (Nameops.add_suffix id "_rect") in
      recursors := KerName.Set.add kn_rec (KerName.Set.add kn_rect !recursors) )
    mib.mind_packets

let is_recursor = function
  | GlobRef.ConstRef c -> KerName.Set.mem (Constant.canonical c) !recursors
  | _ -> false

(** {2 Record tables} *)

(* NB: here, working modulo name equivalence is ok *)

let projs = ref (Core.Ref.Can.Map.empty : (inductive * int) Core.Ref.Can.Map.t)

let init_projs () = projs := Core.Ref.Can.Map.empty

let () = on_reset init_projs

let add_projection n kn ip =
  projs := Core.Ref.Can.Map.add (GlobRef.ConstRef kn) (ip, n) !projs

let is_projection r = Core.Ref.Can.Map.mem r !projs

(** The positions, from 0, of a constructor's arguments declared [unit]
    where Crane lays the constructor out: extraction erases them, as it does
    a proof, a [unit]'s one value being known without being stored. *)
let unit_fields = ref (Core.Ref.Can.Map.empty : int list Core.Ref.Can.Map.t)

let () = on_reset (fun () -> unit_fields := Core.Ref.Can.Map.empty)

let add_unit_fields ctor l = unit_fields := Core.Ref.Can.Map.add ctor l !unit_fields

let unit_fields_of ctor = Option.default [] (Core.Ref.Can.Map.find_opt ctor !unit_fields)

(** The positions, from 0, of a constructor's arguments no constructor type
    keeps -- a proof, a type, a configured implicit, a [unit]. *)
let erased_fields = ref (Core.Ref.Can.Map.empty : int list Core.Ref.Can.Map.t)

let () = on_reset (fun () -> erased_fields := Core.Ref.Can.Map.empty)

let add_erased_fields ctor l = erased_fields := Core.Ref.Can.Map.add ctor l !erased_fields

let erased_fields_of ctor = Option.default [] (Core.Ref.Can.Map.find_opt ctor !erased_fields)

(** The projections of such fields. *)
let unit_projections = ref Core.Ref.Can.Set.empty

let () = on_reset (fun () -> unit_projections := Core.Ref.Can.Set.empty)

let add_unit_projection r = unit_projections := Core.Ref.Can.Set.add r !unit_projections

let is_unit_projection r = Core.Ref.Can.Set.mem r !unit_projections

let projection_arity r = snd (Core.Ref.Can.Map.find r !projs)

let projection_info r = Core.Ref.Can.Map.find r !projs

(** {2 Promoted Type Variables}

    "Promotion" refers to the extraction transformation that converts
    Type-valued record fields into C++ concept type requirements.

    {b Example}: Consider this Coq record type:
    {[
      Record Monoid := {
        m_carrier : Type;
        m_op : m_carrier -> m_carrier -> m_carrier;
        m_id : m_carrier
      }.
    ]}

    During extraction:
    - The [Monoid] record type becomes a C++ concept
    - The [m_carrier] field cannot exist as a struct field (C++ has no "Type" type)
    - Instead, [m_carrier] is "promoted" from a field to a type requirement:
      {[ template <typename I>
         concept Monoid = requires {
           typename I::m_carrier;  // ← promoted field
           ...
         }; ]}

    At usage sites, Crane must distinguish promoted fields from regular fields:
    {[
      Fixpoint mfold (M : Monoid) (l : list (m_carrier M)) : m_carrier M
      (* m_carrier M is a TYPE reference, not a field access *)
    ]}

    becomes:
    {[
      template <Monoid _tcI0>
      static typename _tcI0::m_carrier mfold(
        const std::shared_ptr<List<typename _tcI0::m_carrier>> &l)
      (* ^^^^^^^^^^^^^^^^^^^^^^^ qualified type, not _tcI0->m_carrier *)
    ]}

    This table tracks which record fields were promoted so that usage sites
    can generate correct C++ type qualifications instead of field accesses.
    It maps the field's projection ([ConstRef]) to its variable name. *)

let promoted_type_vars = ref (Core.Ref.Can.Map.empty : Names.Id.t Core.Ref.Can.Map.t)

let init_promoted_type_vars () = promoted_type_vars := Core.Ref.Can.Map.empty

let () = on_reset init_promoted_type_vars

(** Register a record field as having been promoted from a value-level field
    to a type-level parameter during concept generation.

    @param r The GlobRef of the field projection (e.g., [DepRecord.m_carrier])
    @param name The field name as an identifier (e.g., ["m_carrier"]) *)
let add_promoted_type_var r name =
  promoted_type_vars := Core.Ref.Can.Map.add r name !promoted_type_vars

(** Check if a GlobRef refers to a promoted type variable (i.e., a record field
    that became a type requirement in a C++ concept rather than remaining a
    struct field). *)
let is_promoted_type_var r = Core.Ref.Can.Map.mem r !promoted_type_vars

(** Retrieve the name of a promoted type variable if it exists. *)
let promoted_type_var_name r = Core.Ref.Can.Map.find_opt r !promoted_type_vars

let promoted_type_var_fields () = List.map fst (Core.Ref.Can.Map.bindings !promoted_type_vars)

(** The field a promoted type variable is named after, given the name.  A
    name shared by two classes' fields is one file-scope alias in C++ already,
    so the first is as good an answer as any. *)
let promoted_type_var_field name =
  Core.Ref.Can.Map.fold
    (fun r v acc -> if acc = None && Id.equal v name then Some r else acc)
    !promoted_type_vars None

(** Erased type constants, spelled [std::any] in C++: non-promoted type-valued
    record fields like [Hom : Obj -> Obj -> Type] in [PreCategory], dependent
    type families extraction cannot resolve statically; and type definitions or
    axioms whose body extracts to no type ([Core.Type.Unknown], [Core.Type.Axiom]).  Distinguished
    from promoted type vars (simple [Type]-valued fields like [Obj]) and from
    concrete type aliases (standalone definitions like [Force := list Unit]). *)
let (_, add_erased_type_const, is_erased_type_const) =
  make_refset ~name:"erased_type_consts" ()

(** Like {!make_refset_can}, but a reference rooted at a functor parameter
    ([MPbound]) also matches by label alone, not just by canonical kername.

    A functor-parameter projection (e.g. [Ty.sym_semty] inside
    [Module Destruct (Ty : SymTypes)]) has a distinct kername — even
    canonically — from the module type's own member ([SymTypes.sym_semty])
    that gets registered.  Canonical-set membership alone therefore never
    matches uses of the member through the parameter, which is the case we
    actually care about; falling back to a same-label check for [MPbound]
    references bridges that gap. *)
let make_refset_can_with_functor_fallback ~name () =
  let (init_can, add_can, mem_can) = make_refset_can ~name () in
  let labels = ref StringSet.empty in
  let init () =
    init_can ();
    labels := StringSet.empty
  in
  let add r =
    add_can r;
    labels := StringSet.add (Id.to_string (label_of_r r)) !labels
  in
  let mem r =
    mem_can r
    ||
    match base_mp (modpath_of_r r) with
    | MPbound _ -> StringSet.mem (Id.to_string (label_of_r r)) !labels
    | _ -> false
  in
  (init, add, mem)

(** Value-dependent type schemes: constants (typically Module Type
    [Parameter]s) whose kind takes a VALUE argument, e.g.
    [sym_semty : sym -> Type].  A type family applied to a runtime value is not
    representable as a C++ type, so [convert_core_type_to_cpp_type] erases it to
    [std::any] rather than emitting [typename M::sym_semty].  Detected at
    extraction time via [type_sign_vl] (more signature slots than type vars);
    see {!make_refset_can_with_functor_fallback} for why functor-parameter
    matching needs the label fallback. *)
let (_, add_value_dep_type_scheme, is_value_dep_type_scheme)
  =
  make_refset_can_with_functor_fallback ~name:"value_dep_type_schemes" ()

(* An applied instance, as the Rocq type writes it: a head and what it is
   applied to, recursively.  [Carg_unknown] is an argument whose head is not a
   constant -- a context variable, typically -- which the reader fills
   positionally from the instances it is holding.

   A pair of head and arity would not do.  [@ParamsV natIPtr] and [@ParamsV IP]
   have the same head and the same arity, and the reader has to spell one of
   them; given only the arity it can do no better than invent an argument, and
   the argument it invents is the head again. *)
type class_arg = Carg of GlobRef.t * class_arg list | Carg_unknown

(* The class an instance instantiates, and the instances that class is applied
   to.  [PIV : @PI ProvenanceV PointerV] records [(PI, [Carg (ProvenanceV, []);
   Carg (PointerV, [Carg_unknown])])].  None of this survives into the Core type,
   where the class stands alone as [PI]; the Rocq type is the only place it is
   visible, so it is taken there. *)
let instance_class_shapes =
  ref (Core.Ref.Can.Map.empty : (GlobRef.t * class_arg list) Core.Ref.Can.Map.t)

let init_instance_class_shapes () =
  instance_class_shapes := Core.Ref.Can.Map.empty

let () = on_reset init_instance_class_shapes

let () =
  register_census "instance_class_shapes" (fun () ->
      Core.Ref.Can.Map.cardinal !instance_class_shapes )

let add_instance_class_shape r shape =
  instance_class_shapes := Core.Ref.Can.Map.add r shape !instance_class_shapes

let get_instance_class_shape r = Core.Ref.Can.Map.find_opt r !instance_class_shapes

(* The instances a declaration's type applies to its own class binders, each
   argument given by the binder's ordinal among them.  [get_size : forall {Pa :
   Params}, @memM Pa (@MemStateV Pa) nat] records [(MemStateV, [0])]: the Core
   type keeps [memM] and neither of its dictionary arguments, and a body that
   only forwards to another declaration names no instance either. *)
let context_instance_apps =
  ref (Core.Ref.Can.Map.empty : (GlobRef.t * int list) list Core.Ref.Can.Map.t)

let init_context_instance_apps () = context_instance_apps := Core.Ref.Can.Map.empty

let () = on_reset init_context_instance_apps

let add_context_instance_apps r apps =
  context_instance_apps := Core.Ref.Can.Map.add r apps !context_instance_apps

let get_context_instance_apps r =
  Option.default [] (Core.Ref.Can.Map.find_opt r !context_instance_apps)

(* [g : @e i -> nat] depends on [i] though no Core term names it, the
   dictionary being erased: the types [e]'s payloads take from the class are
   spelled through [i].  Read once [r] is extracted. *)
let type_instances r =
  let rec of_arg = function
    | Carg_unknown -> []
    | Carg (g, args) -> (if builds_instance g then [g] else []) @ List.concat_map of_arg args
  in
  ( match get_instance_class_shape r with
  | Some (_, args) -> List.concat_map of_arg args
  | None -> [] )
  @ List.map fst (get_context_instance_apps r)

(* The class instances an inductive's constructor field types name.

   [Variant dval := DPtr (p : @ptr ProvenanceV PointerV)] depends on
   [PointerV], and on whatever [PointerV] is applied to, through nothing the Core
   inductive keeps: the dictionary is erased and [ptr] arrives applied to no
   arguments.  Recorded in the same shape as {!instance_class_shapes} -- a
   {!class_arg} -- so that one reader serves both. *)
let ind_class_arg_shapes = ref (Core.Ref.User.Map.empty : class_arg list Core.Ref.User.Map.t)

let init_ind_class_arg_shapes () = ind_class_arg_shapes := Core.Ref.User.Map.empty

let () = on_reset init_ind_class_arg_shapes

let add_ind_class_arg r shape =
  let prev = Option.default [] (Core.Ref.User.Map.find_opt r !ind_class_arg_shapes) in
  if not (List.mem shape prev) then
    ind_class_arg_shapes := Core.Ref.User.Map.add r (prev @ [shape]) !ind_class_arg_shapes

let get_class_args_own r =
  Option.default [] (Core.Ref.User.Map.find_opt r !ind_class_arg_shapes)

(* The promoted type variables an inductive's constructor payloads mention.

   An inductive declared under a [Context {IP : IPtr}] may carry a field whose
   type is a field of that context variable -- [DPtr (p : ptr)].  The
   dictionary is erased, so the Core inductive has no parameter for it and the
   field's type resolves to the file-scope [using ptr = std::any;]: the
   emitted struct claims to be one type when it is one per instance.  The
   names it mentions are what it is really parameterised by, and they are
   listed here in order of first appearance.

   Computed on demand and cached, not recorded during extraction: whether a
   reference is a promoted variable is only settled once the class it belongs
   to has been extracted, and an inductive may be reached before that. *)
let promoted_type_params_cache = ref (Core.Ref.User.Map.empty : Id.t list Core.Ref.User.Map.t)

let init_ind_promoted_params () = promoted_type_params_cache := Core.Ref.User.Map.empty

let () = on_reset init_ind_promoted_params

(* The right-hand side of a type-level [Definition], recorded because the same
   questions are asked of it as of an inductive: a [Definition dbox : Type :=
   (dval * nat)] under a [Context] depends on that context variable through its
   body, and an alias has no constructors for a closure over payloads to
   reach. *)
let type_alias_bodies = ref (Core.Ref.Can.Map.empty : Core.Type.t Core.Ref.Can.Map.t)

let init_type_alias_bodies () = type_alias_bodies := Core.Ref.Can.Map.empty

let () = on_reset init_type_alias_bodies

let has_type_alias_body r = Core.Ref.Can.Map.mem r !type_alias_bodies

let add_type_alias_body r t =
  type_alias_bodies := Core.Ref.Can.Map.add r t !type_alias_bodies

(* The global a chain of type aliases from [r] ends in: [r] itself when it
   is no alias, or its body is no applied global. *)
let rec type_alias_head r =
  match Core.Ref.Can.Map.find_opt r !type_alias_bodies with
  | Some (Core.Type.Global_app {head = r'; _}) when not (GlobRef.CanOrd.equal r r') ->
    type_alias_head r'
  | _ -> r

(* The types [r]'s own definition writes: an inductive's constructor payloads,
   a type alias's right-hand side.  Folded with [f] over every subterm. *)
let fold_type_body_types f r acc =
  let roots =
    match r with
    | GlobRef.IndRef (kn, _) ->
      ( try
          let ind = unsafe_lookup_ind kn in
          match ind.Core.Inductive.kind with
          (* A class's fields are read like any other payload, and what keeps
             it from being parameterised by its own contents is
             {!declares_promoted_var} below, which is the precise statement of
             it: a class is not parameterised by the associated types it
             declares, and it says nothing about the ones it merely mentions.

             Classes cannot be skipped outright, because a dependence may
             arrive through a third type: [Class ToDvalueBase I := { tdb : I
             -> dvalue_base }] names no class at all, while [dvalue_base] -- a
             [Variant] from the same section -- is parameterised by [ptr] and
             [iptr].  Skipping the class would leave both spellings to the
             file-scope [using ptr = std::any;]. *)
          | Core.Inductive.Kind.Type_class _ ->
            List.map (fun (f : Core.Record.Field.t) -> f.type_) (get_record_field_bindings r)
          | _ ->
            Array.fold_left
              (fun acc (p : Core.Inductive.Packet.t) ->
                Array.fold_left (fun acc l -> acc @ l) acc p.Core.Inductive.Packet.constructor_argument_types )
              [] ind.Core.Inductive.packets
        with Not_found | Invalid_argument _ -> [] )
    | GlobRef.ConstRef _ ->
      ( match Core.Ref.Can.Map.find_opt r !type_alias_bodies with
      | Some t -> [t]
      | None -> [] )
    | _ -> []
  in
  let acc = ref acc in
  let rec collect t =
    acc := f !acc t;
    match t with
    | Core.Type.Global_app {type_arguments = ts; _} -> List.iter collect ts
    | Core.Type.Arrow {parameter = a; result = b} -> collect a; collect b
    | Core.Type.Meta {contents = Some t} -> collect t
    | _ -> ()
  in
  List.iter collect roots;
  !acc

(* The type globals [r]'s definition reaches, transitively, [r] excluded.
   Depending on a type that depends on a promoted type variable is depending on
   the variable, so the properties below are the closure of a one-hop test over
   this relation: a type declared in the same [Section] arrives as a payload or
   an alias body that names no class field itself. *)
let rec type_globals_reached ~seen r =
  let seen = r :: seen in
  let known g =
    match g with
    | GlobRef.IndRef _ -> true
    | GlobRef.ConstRef _ -> Core.Ref.Can.Map.mem g !type_alias_bodies
    | _ -> false
  in
  fold_type_body_types
    (fun acc t ->
      match t with
      | Core.Type.Global_app {head = g; _}
        when known g
             && (not (List.exists (GlobRef.CanOrd.equal g) seen))
             && not (List.exists (GlobRef.CanOrd.equal g) acc) ->
        List.fold_left
          (fun acc k ->
            if List.exists (GlobRef.CanOrd.equal k) acc then acc else acc @ [k]
            )
          (acc @ [g])
          (type_globals_reached ~seen g)
      | _ -> acc )
    r []

(* An inductive is keyed by its block: the closure runs over every packet. *)
let type_key = function
  | GlobRef.IndRef (kn, _) -> GlobRef.IndRef (kn, 0)
  | r -> r

(* Whether [g] is one of the associated types [r] itself declares.

   A class is parameterised by the promoted variables it {e mentions} and not
   by the ones it {e declares}: [Params] declaring [ptr] is what makes [ptr] a
   variable in the first place, so [Params] taking a [ptr] parameter would be
   circular, while [ToDvalueBase] mentioning one through a field's type is an
   ordinary dependence. *)
let declares_promoted_var r g =
  List.exists
    (fun (f : Core.Record.Field.t) ->
      match f.projection with
      | Some fr -> GlobRef.CanOrd.equal fr g
      | None -> false )
    (get_record_field_bindings (type_key r))

(* The promoted type variables [r]'s own definition names, one hop. *)
let own_promoted_type_params r =
  fold_type_body_types
    (fun acc t ->
      match t with
      | Core.Type.Global_app {head = g; _}
        when is_promoted_type_var g && not (declares_promoted_var r g) ->
        ( match promoted_type_var_name g with
        | Some v when not (List.exists (Id.equal v) acc) -> acc @ [v]
        | _ -> acc )
      | _ -> acc )
    r []

let promoted_type_params r =
  let r = type_key r in
  match Core.Ref.User.Map.find_opt r !promoted_type_params_cache with
  | Some v -> v
  | None ->
    let v =
      List.fold_left
        (fun acc k ->
          List.fold_left
            (fun acc v ->
              if List.exists (Id.equal v) acc then acc else acc @ [v] )
            acc
            (own_promoted_type_params k) )
        (own_promoted_type_params r)
        (type_globals_reached ~seen:[] r)
    in
    promoted_type_params_cache := Core.Ref.User.Map.add r v !promoted_type_params_cache;
    v

let ind_promoted_params kn = promoted_type_params (GlobRef.IndRef (kn, 0))

(* Transitive, for the same reason {!promoted_type_params} is: a type inherits
   the instances the types it reaches were declared against. *)
let get_type_class_args r =
  let r = type_key r in
  List.fold_left
    (fun acc k ->
      List.fold_left
        (fun acc sh -> if List.mem sh acc then acc else acc @ [sh])
        acc
        (get_class_args_own k) )
    (get_class_args_own r)
    (type_globals_reached ~seen:[] r)

(** {2 Table of used axioms} *)

let info_axioms = ref Core.Ref.Can.Set.empty

let log_axioms = ref Core.Ref.Can.Set.empty

(* Whether a definition is a cofixpoint, or only throws, is a fact about the
   definition, and it decides whether naming it calls it
   ({!Core_to_cpp.Suspension.thunk_reason}): keyed canonically, so a reference
   through a module alias is called as the definition's own name is. *)
let cofixpoints = ref Core.Ref.Can.Set.empty

let symbols = ref Core.Ref.User.Map.empty

let init_axioms () =
  info_axioms := Core.Ref.Can.Set.empty;
  log_axioms := Core.Ref.Can.Set.empty;
  cofixpoints := Core.Ref.Can.Set.empty;
  symbols := Core.Ref.User.Map.empty

let () = on_reset init_axioms

let add_info_axiom r = info_axioms := Core.Ref.Can.Set.add r !info_axioms

let remove_info_axiom r = info_axioms := Core.Ref.Can.Set.remove r !info_axioms

let add_log_axiom r = log_axioms := Core.Ref.Can.Set.add r !log_axioms

let add_cofixpoint r = cofixpoints := Core.Ref.Can.Set.add r !cofixpoints

let is_cofixpoint r = Core.Ref.Can.Set.mem r !cofixpoints

let add_symbol r =
  symbols :=
    Core.Ref.User.Map.update
      r
      (function
        | Some l -> Some l
        | _ -> Some [] )
      !symbols

let add_symbol_rule r l =
  symbols :=
    Core.Ref.User.Map.update
      r
      (function
        | Some lst -> Some (l :: lst)
        | _ -> Some [l] )
      !symbols

let opaques = ref Core.Ref.Can.Set.empty

let init_opaques () = opaques := Core.Ref.Can.Set.empty

let () = on_reset init_opaques

let add_opaque r = opaques := Core.Ref.Can.Set.add r !opaques

let remove_opaque r = opaques := Core.Ref.Can.Set.remove r !opaques

(** {2 Extraction modes: modular or monolithic, library or minimal ?

Nota:
 - Crane Recursive Extraction : monolithic, minimal
 - Crane Separate Extraction : modular, minimal
 - Crane Extraction Library : modular, library} *)

let modular_ref = ref false

let library_ref = ref false

let set_modular b = modular_ref := b

let modular () = !modular_ref

let set_library b = library_ref := b

let library () = !library_ref

let extrcompute = ref false

let set_extrcompute b = extrcompute := b

let is_extrcompute () = !extrcompute

(** {2 Printing} *)

(* The following functions work even on objects not in [Global.env ()].
   Warning: for inductive objects, this only works if the inductive was added
   to the extraction tables ({!add_ind}) earlier; otherwise only the Nametab
   can be asked, and it knows only currently visible objects. *)

(** Returns the basename identifier for a global reference, falling back to
    Nametab if extraction tables have no entry. *)
let safe_basename_of_global r =
  let last_chance r =
    try Nametab.basename_of_global r
    with Not_found ->
      anomaly
        (Pp.str
           "Inductive object unknown to extraction and not globally visible." )
  in
  let open GlobRef in
  match r with
  | ConstRef kn -> Constant.label kn
  | IndRef (kn, 0) -> MutInd.label kn
  | IndRef (kn, i) ->
    ( try (unsafe_lookup_ind kn).packets.(i).name
      with Not_found -> last_chance r )
  | ConstructRef ((kn, i), j) ->
    ( try (unsafe_lookup_ind kn).packets.(i).constructor_names.(j - 1)
      with Not_found -> last_chance r )
  | VarRef v -> v

(** Converts a global reference to its shortest qualified string name. *)
let string_of_global r =
  try string_of_qualid (Nametab.shortest_qualid_of_global Id.Set.empty r)
  with Not_found -> Id.to_string (safe_basename_of_global r)

let safe_pr_global r = str (string_of_global r)

(** The kernel name of [r], spelled out in full.

    Every other name in this module is the shortest one that reads well, which
    is what a message to a user wants.  A diagnostic aimed at whoever is
    debugging Crane wants the opposite: two constants that print the same are
    the whole difficulty, and a column that cannot tell them apart sends the
    reader looking for a second bug. *)
let kername_of_global r =
  let s kn = KerName.to_string kn in
  match r with
  | GlobRef.ConstRef c -> s (Constant.user c)
  | GlobRef.IndRef (mind, i) ->
    Printf.sprintf "%s,%d" (s (MutInd.user mind)) i
  | GlobRef.ConstructRef ((mind, i), j) ->
    Printf.sprintf "%s,%d,%d" (s (MutInd.user mind)) i j
  | GlobRef.VarRef v -> Id.to_string v

(** Like [safe_pr_global] but with full qualification.  Where the Nametab has
    no path, only a constant can be printed (from its kernel name). *)
let safe_pr_long_global r =
  try Printer.pr_global r
  with Not_found ->
    ( match r with
    | GlobRef.ConstRef kn ->
      let mp, l = KerName.repr (Constant.user kn) in
      str (ModPath.to_string mp ^ "." ^ Id.to_string l)
    | _ -> assert false )

let pr_long_mp mp =
  try pr_path (Nametab.path_of_module mp)
  with Not_found ->
    str (ModPath.to_string mp)

let pr_long_global ref = pr_path (Nametab.path_of_global ref)

(** {1 Warning and Error messages} *)

let err ?loc s = user_err ?loc s

let warn_extraction_axiom_to_realize =
  CWarnings.create
    ~name:"crane-extraction-axiom-to-realize"
    ~category:CWarnings.CoreCategories.extraction
    (fun axioms ->
    let s = if Int.equal (List.length axioms) 1 then "axiom" else "axioms" in
    strbrk ("The following " ^ s ^ " must be realized in the extracted code:")
    ++ hov 1 (spc () ++ prlist_with_sep spc safe_pr_global axioms)
    ++ str "."
    ++ fnl () )

let warn_extraction_logical_axiom =
  CWarnings.create
    ~name:"crane-extraction-logical-axiom"
    ~category:CWarnings.CoreCategories.extraction
    (fun axioms ->
    let s =
      if Int.equal (List.length axioms) 1 then "axiom was" else "axioms were"
    in
    strbrk ("The following logical " ^ s ^ " encountered:")
    ++ hov 1 (spc () ++ prlist_with_sep spc safe_pr_global axioms ++ str ".\n")
    ++ strbrk "Having invalid logical axiom in the environment when extracting"
    ++ spc ()
    ++ strbrk "may lead to incorrect or non-terminating ML terms."
    ++ fnl () )

let warn_extraction_symbols =
  let pp_symb_with_rules (symb, rules) =
    safe_pr_global symb
    ++
    if List.is_empty rules then
      str " (no rules)"
    else
      str ":" ++ spc () ++ prlist_with_sep spc Id.print rules
  in
  CWarnings.create
    ~name:"crane-extraction-symbols"
    ~category:CWarnings.CoreCategories.extraction
    (fun symbols ->
    strbrk "The following symbols and rules were encountered:"
    ++ fnl ()
    ++ prlist_with_sep fnl pp_symb_with_rules symbols
    ++ fnl ()
    ++ strbrk "The symbols must be realized such that the rewrite rules apply,"
    ++ spc ()
    ++ strbrk "or extraction may lead to incorrect or non-terminating ML terms."
    ++ fnl () )

let warning_axioms () =
  let info_axioms = Core.Ref.Can.Set.elements !info_axioms in
  if not (List.is_empty info_axioms) then
    warn_extraction_axiom_to_realize info_axioms;
  let log_axioms = Core.Ref.Can.Set.elements !log_axioms in
  if not (List.is_empty log_axioms) then
    warn_extraction_logical_axiom log_axioms;
  let symbols = Core.Ref.User.Map.bindings !symbols in
  if not (List.is_empty symbols) then
    warn_extraction_symbols symbols

let warn_extraction_opaque_accessed =
  CWarnings.create
    ~name:"crane-extraction-opaque-accessed"
    ~category:CWarnings.CoreCategories.extraction
    (fun lst ->
    strbrk "The extraction is currently set to bypass opacity, "
    ++ strbrk "the following opaque constant bodies have been accessed :"
    ++ lst
    ++ str "."
    ++ fnl () )

let warn_extraction_opaque_as_axiom =
  CWarnings.create
    ~name:"crane-extraction-opaque-as-axiom"
    ~category:CWarnings.CoreCategories.extraction
    (fun lst ->
    strbrk "The extraction now honors the opacity constraints by default, "
    ++ strbrk "the following opaque constants have been extracted as axioms :"
    ++ lst
    ++ str "."
    ++ fnl ()
    ++ strbrk
         "If necessary, use \"Set Extraction AccessOpaque\" to change this."
    ++ fnl () )

let warning_opaques accessed =
  let opaques = Core.Ref.Can.Set.elements !opaques in
  if not (List.is_empty opaques) then
    let lst = hov 1 (spc () ++ prlist_with_sep spc safe_pr_global opaques) in
    if accessed then
      warn_extraction_opaque_accessed lst
    else
      warn_extraction_opaque_as_axiom lst

let warning_ambiguous_name =
  CWarnings.create
    ~name:"crane-extraction-ambiguous-name"
    ~category:CWarnings.CoreCategories.extraction
    ~quickfix:(fun ~loc (_, mp, r) -> List.map (Quickfix.make ~loc) [pr_long_mp mp; pr_long_global r])
    (fun (q, mp, r) ->
    strbrk "The name "
    ++ pr_qualid q
    ++ strbrk " is ambiguous, "
    ++ strbrk "do you mean module "
    ++ pr_long_mp mp
    ++ strbrk " or object "
    ++ pr_long_global r
    ++ str " ?"
    ++ fnl ()
    ++ strbrk "First choice is assumed, for the second one please use "
    ++ strbrk "fully qualified name."
    ++ fnl () )

let error_axiom_scheme ?loc r i =
  err
    ?loc
    ( str "The type scheme axiom "
    ++ spc ()
    ++ safe_pr_global r
    ++ spc ()
    ++ str "needs "
    ++ int i
    ++ str " type variable(s)." )

let check_inside_section () =
  if Lib.sections_are_opened () then
    err
      ( str "You can't do that within a section."
      ++ fnl ()
      ++ str "Close it and try again." )

let error_constant ?loc r =
  err ?loc (safe_pr_global r ++ str " is not a constant.")

let error_inductive ?loc r =
  err ?loc (safe_pr_global r ++ spc () ++ str "is not an inductive type.")

let error_nb_cons () = err (str "Not the right number of constructors.")

let error_no_module_expr mp =
  err
    ( str "The module "
    ++ pr_long_mp mp
    ++ str " has no body, it probably comes from\n"
    ++ str "some Declare Module outside any Module Type.\n"
    ++ str "This situation is currently unsupported by the extraction." )

let error_singleton_become_prop ind =
  err
    ( str "The informative inductive type "
    ++ safe_pr_global (IndRef ind)
    ++ str " has a Prop instance"
    ++ str "."
    ++ fnl ()
    ++ str "This happens when a sort-polymorphic singleton inductive type\n"
    ++ str "has logical parameters, such as (I,I) : (True * True) : Prop.\n"
    ++ str "Extraction cannot handle this situation yet.\n"
    ++ str "Instead, use a sort-monomorphic type such as (True /\\ True)" )

let error_unknown_module ?loc m =
  err ?loc (str "Module" ++ spc () ++ pr_qualid m ++ spc () ++ str "not found.")


let error_not_visible r =
  err
    ( safe_pr_global r
    ++ str " is not directly visible.\n"
    ++ str "For example, it may be inside an applied functor.\n"
    ++ str "Use Recursive Extraction to get the whole environment." )

let error_MPfile_as_mod mp b =
  let s1 = if b then "asked" else "required" in
  let s2 = if b then "extract some objects of this module or\n" else "" in
  err
    (str
       ( "Extraction of file "
       ^ raw_string_of_modfile mp
       ^ ".v as a module is "
       ^ s1
       ^ ".\n"
       ^ "Monolithic Extraction cannot deal with this situation.\n"
       ^ "Please "
       ^ s2
       ^ "use (Recursive) Extraction Library instead.\n" ) )

(** Extract argument names from a global definition's type by decomposing the
    product. *)
let argnames_of_global r =
  let env = Global.env () in
  let typ, _ = Typeops.type_of_global_in_context env r in
  let rels, _ = decompose_prod (Reduction.whd_all env typ) in
  List.rev_map (fun x -> Context.binder_name (fst x)) rels

let msg_of_implicit = function
  | Core.Erasure_reason.Configured_implicit {entity = r; position = i} ->
    let name =
      match List.nth (argnames_of_global r) (i - 1) with
      | Anonymous -> ""
      | Name id -> "(" ^ Id.to_string id ^ ") "
    in
    String.ordinal i ^ " argument " ^ name ^ "of " ^ string_of_global r
  | Core.Erasure_reason.Type_argument | Core.Erasure_reason.Proof -> ""

let error_remaining_implicit k =
  let s = msg_of_implicit k in
  err
    ( str ("An implicit occurs after extraction : " ^ s ^ ".")
    ++ fnl ()
    ++ str "Please check your Extraction Implicit declarations."
    ++ fnl ()
    ++ str "You might also try Unset Extraction SafeImplicits to force"
    ++ fnl ()
    ++ str "the extraction of unsafe code and review it manually." )

let warn_extraction_remaining_implicit =
  CWarnings.create
    ~name:"crane-extraction-remaining-implicit"
    ~category:CWarnings.CoreCategories.extraction
    (fun s ->
    strbrk ("At least an implicit occurs after extraction : " ^ s ^ ".")
    ++ fnl ()
    ++ strbrk "Extraction SafeImplicits is unset, extracting nonetheless,"
    ++ strbrk "but this code is potentially unsafe, please review it manually." )

let warning_remaining_implicit k =
  let s = msg_of_implicit k in
  warn_extraction_remaining_implicit s

let check_loaded_modfile mp =
  match base_mp mp with
  | MPfile dp ->
    if not (Library.library_is_loaded dp) then (
      match
        base_mp (extraction_current_mp ())
      with
      | MPfile dp' when not (DirPath.equal dp dp') ->
        err (str "Please load library " ++ DirPath.print dp ++ str " first.")
      | _ -> () )
  | _ -> ()

let info_file f =
  Flags.if_verbose
    Feedback.msg_info
    (str ("The file " ^ f ^ " has been created by extraction."))

(** {1 The Extraction auxiliary commands} *)

(* The objects defined below should survive an arbitrary time, so we register
   them to Rocq save/undo mechanism. *)

let my_bool_option name value =
  let {Goptions.get} =
    declare_bool_option_and_ref ~key:["Crane"; "Extraction"; name] ~value ()
  in
  get

(** {2 Crane Extraction Output Directory} *)

let warn_using_current_directory =
  CWarnings.(
    create
      ~name:"crane-extraction-default-directory"
      ~category:CoreCategories.extraction )
    (fun s ->
    Pp.(
      strbrk "Setting extraction output directory by default to \""
      ++ str s
      ++ strbrk "\". Use \""
      ++ str "Set Crane Extraction Output Directory"
      ++ strbrk "\" or command line option \"-output-directory\" to "
      ++ strbrk "set a different directory for extracted files to appear in." ) )

let output_directory_key = ["Crane"; "Extraction"; "Output"; "Directory"]

let {Goptions.get = output_directory} =
  declare_stringopt_option_and_ref
    ~stage:Summary.Stage.Interp
    ~value:None
    ~key:output_directory_key
    ()

(* A census that writes no files creates no directory for them either. *)
let ensure_directory dir = if not (Probe.census_dry ()) then System.mkdir dir

let output_directory () =
  match (output_directory (), !System.output_directory) with
  | Some dir, _ | None, Some dir ->
    ensure_directory dir;
    dir
  | None, None ->
    let pwd = Sys.getcwd () in
    warn_using_current_directory pwd;
    (* Note: in case of error in the caller of output_directory, the effect of
       the setting will be undo *)
    set_string_option_value ~stage:Summary.Stage.Interp output_directory_key pwd;
    pwd

(* Get output directory with module subdirectory appended. This is used to
   output files to the same subdirectory structure as the source.

   Example: For a source file at tests/basics/list/List.v with base output ".",
   the library path is CraneTestsBasics.list.List. This function extracts "list"
   as the subdirectory and returns "./list/", creating it if needed.

   The subdirectory extraction works by parsing the DirPath which is stored in
   reverse order: [List; list; CraneTestsBasics]. The second element (subdir)
   corresponds to the immediate parent directory of the source file.

   Falls back to base_dir if the path structure doesn't match or on any
   error. *)
let output_directory_for_module () =
  let base_dir = output_directory () in
  try
    let dp = Lib.library_dp () in
    let parts = Names.DirPath.repr dp in
    match parts with
    | _mod_name :: subdir :: _rest when List.length parts >= 2 ->
      let subdir_name = Names.Id.to_string subdir in
      let full_path = Filename.concat base_dir subdir_name in
      ensure_directory full_path;
      full_path
    | _ -> base_dir
  with _ -> base_dir

(* The targets already extracted to in this session.  A second extraction to
   one of them would overwrite the first's files with no trace of it. *)
let claimed_output_targets : (string, unit) Hashtbl.t = Hashtbl.create 7

(** Take a user-supplied extraction target for this extraction, rejecting one
    already taken in this session and one that could place generated files
    outside the configured output directory.

    A monolithic extraction target such as [Crane Extraction "f" M] flows
    directly into the [.h]/[.cpp] output paths. Allowing an absolute path or a
    [..] component would let a malicious Rocq source create or overwrite files
    anywhere the extracting user can write (CWE-22/CWE-73). We therefore reject
    absolute paths and any parent-directory component outright; ordinary
    relative subpaths (e.g. ["sub/name"]) remain allowed and, being relative and
    free of [..], are guaranteed to stay under the output directory. *)
let claim_output_target target =
  if Hashtbl.mem claimed_output_targets target then
    CErrors.user_err
      Pp.(
        strbrk
          "Crane extraction target has already been extracted to in this file, \
           and a second extraction would overwrite it: "
        ++ str target
        ++ strbrk
             ".  Name the modules in one command to put them in one unit, or \
              give this one a target of its own." );
  if not (Filename.is_relative target) then
    CErrors.user_err
      Pp.(
        strbrk
          "Crane extraction target must be a relative path within the output \
           directory, but got an absolute path: "
        ++ str target );
  if
    List.exists
      (fun component -> String.equal component Filename.parent_dir_name)
      (String.split_on_char '/' target)
  then
    CErrors.user_err
      Pp.(
        strbrk
          "Crane extraction target must not contain a '..' path component: "
        ++ str target );
  Hashtbl.replace claimed_output_targets target ()

(* The C++ unit each Rocq library was extracted into.  A later extraction that
   depends on that library must include its header rather than re-emit its
   declarations, which would be a duplicate symbol at link time.  The map is
   written into the [.vo] so that [Require]-ing the library carries it.  Each
   claim keeps the library whose compilation made it, and the type
   declarations of the library the unit did not write because nothing it
   wrote named them ([Emit.Unused_types]). *)
let extracted_units = Summary.ref ModPath.Map.empty ~name:"CraneExtractedUnits"

let set_extracted_unit mp claim =
  extracted_units := ModPath.Map.add mp claim !extracted_units

let extracted_units_object : ModPath.t * (string * DirPath.t * GlobRef.t list) -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Extracted Units"
       ~cache:(fun (mp, claim) -> set_extracted_unit mp claim)
       ~subst:None

let claim_extracted_unit ?(unwritten = []) mp target =
  if not (ModPath.Map.mem mp !extracted_units) then
    Lib.add_leaf (extracted_units_object (mp, (target, Lib.library_dp (), unwritten)))

let extracted_unit_of mp =
  match ModPath.Map.find_opt mp !extracted_units with
  | Some (target, dp, _) when not (DirPath.equal dp (Lib.library_dp ())) -> Some target
  | _ -> None

let unwritten_by_claimant mp r =
  match ModPath.Map.find_opt mp !extracted_units with
  | Some (_, dp, unwritten) when not (DirPath.equal dp (Lib.library_dp ())) -> List.exists (GlobRef.CanOrd.equal r) unwritten
  | _ -> false

(** {2 Crane Extraction AccessOpaque} *)

let access_opaque = my_bool_option "AccessOpaque" true

(** {2 Crane Extraction AutoInline} *)

let auto_inline = my_bool_option "AutoInline" false

(** {2 Crane Extraction TypeExpand} *)

let type_expand = my_bool_option "TypeExpand" true

(** {2 Crane Extraction Optimize} *)

(** Optimization flags controlling which simplification passes are enabled. *)
type opt_flag = {
  opt_kill_dum : bool; (* 1 *)
  opt_fix_fun : bool; (* 2 *)
  opt_case_iot : bool; (* 4 *)
  opt_case_idr : bool; (* 8 *)
  opt_case_idg : bool; (* 16 *)
  opt_case_cst : bool; (* 32 *)
  opt_case_fun : bool; (* 64 *)
  opt_case_app : bool; (* 128 *)
  opt_let_app : bool; (* 256 *)
  opt_lin_let : bool; (* 512 *)
  opt_lin_beta : bool;
}
(* 1024 *)

let kth_digit n k = not (Int.equal (n land (1 lsl k)) 0)

(** Decodes an integer bitmask into individual optimization flags. *)
let flag_of_int n =
  {
    opt_kill_dum = kth_digit n 0;
    opt_fix_fun = kth_digit n 1;
    opt_case_iot = kth_digit n 2;
    opt_case_idr = kth_digit n 3;
    opt_case_idg = kth_digit n 4;
    opt_case_cst = kth_digit n 5;
    opt_case_fun = kth_digit n 6;
    opt_case_app = kth_digit n 7;
    opt_let_app = kth_digit n 8;
    opt_lin_let = kth_digit n 9;
    opt_lin_beta = kth_digit n 10;
  }

(* For the moment, we allow by default everything except : - the type-unsafe
   optimization [opt_case_idg], which anyway cannot be activated currently (cf
   [Core_util.branch_as_fun]) - the linear let and beta reduction [opt_lin_let] and
   [opt_lin_beta] (may lead to complexity blow-up, subsumed by finer reductions
   when inlining recursors). *)

let int_flag_init =
  1 + 2 + 4 + 8 (*+ 16*) + 32 + 64 + 128 + 256 (*+ 512 + 1024*)

let int_flag_ref = ref int_flag_init

let opt_flag_ref = ref (flag_of_int int_flag_init)

let chg_flag n =
  int_flag_ref := n;
  opt_flag_ref := flag_of_int n

let optims () = !opt_flag_ref

let () =
  declare_bool_option
    {
      optstage = Summary.Stage.Interp;
      optdepr = None;
      optkey = ["Crane"; "Extraction"; "Optimize"];
      optread = (fun () -> not (Int.equal !int_flag_ref 0));
      optwrite = (fun b -> chg_flag (if b then int_flag_init else 0));
    }

let () =
  declare_int_option
    {
      optstage = Summary.Stage.Interp;
      optdepr = None;
      optkey = ["Crane"; "Extraction"; "Flag"];
      optread = (fun _ -> Some !int_flag_ref);
      optwrite =
        (function
          | None -> chg_flag 0
          | Some i -> chg_flag (max i 0) );
    }

(* Whether the generated C++ is laid out ({!Emit.Layout}): ["None"] keeps
   the printer's text as written, any other value lays it out.  The values
   clang-format styles once named are accepted and lay out alike. *)
let {Goptions.get = format_style} =
  declare_string_option_and_ref ~key:["Crane"; "Format"; "Style"] ~value:"LLVM" ()

let {Goptions.get = bde_dir} =
  declare_string_option_and_ref ~key:["Crane"; "BDE"; "Directory"] ~value:"" ()

(* This option controls whether "dummy lambda" are removed when a toplevel
   constant is defined. *)
let {Goptions.get = conservative_types} =
  declare_bool_option_and_ref
    ~key:["Crane"; "Extraction"; "Conservative"; "Types"]
    ~value:false
    ()

(* This option enables the loopify pass, which converts recursive functions into
   iterative while loops to prevent stack overflow on deep inputs. *)
let {Goptions.get = loopify_option} =
  declare_bool_option_and_ref ~key:["Crane"; "Loopify"] ~value:false ()

let loopify () = loopify_option () || Probe.census ()

(* When set, the loopify pass reports the outcome it reached for every
   recursive function it saw: the strategy that fired, or the reason it
   declined.  Purely diagnostic; it does not change what is emitted. *)
let {Goptions.get = loopify_diagnostics_opt} =
  declare_bool_option_and_ref
    ~key:["Crane"; "Loopify"; "Diagnostics"]
    ~value:false
    ()

(* Also honour an environment variable, so a whole corpus can be swept for
   loopify coverage without editing every .v file to set the option. *)
let loopify_diagnostics_env =
  lazy (try Sys.getenv "CRANE_LOOPIFY_DIAGNOSTICS" <> "" with Not_found -> false)

let loopify_diagnostics () =
  loopify_diagnostics_opt () || Lazy.force loopify_diagnostics_env

(* When set, a function that loopify declines (or that still contains a
   self-call after transformation) is a hard error rather than a silent
   fallback to C++ recursion. *)
let {Goptions.get = loopify_strict} =
  declare_bool_option_and_ref ~key:["Crane"; "Loopify"; "Strict"] ~value:false ()

(* Suffix of a dotted kernel-name-string path: the last [n] '.'-separated
   components. Used as a fallback match key for functor-internal
   registrations below (both arena and, further down, guard-compare). *)
let key_suffix n key =
  let parts = String.split_on_char '.' key in
  let len = List.length parts in
  if len <= n then key
  else String.concat "." (List.filteri (fun i _ -> i >= len - n) parts)

(* Per-function loopify/noloopify table. First set = force-loopify, second set =
   force-noloopify. *)
let empty_loopify_table = (Core.Ref.User.Set.empty, Core.Ref.User.Set.empty)

let loopify_table = Summary.ref empty_loopify_table ~name:"CraneExtrLoopify"

(* A function defined inside a functor is extracted from the functor's body,
   which is a different global from the one a command can name: [Crane
   NoLoopify ZMap.Raw.add] names the [add] of the instance [ZMap], while the
   code is generated from [FMapAVL.Raw]'s own [add], and members of a functor
   cannot be named at all.  So an entry also matches, when the exact lookup
   misses, a constant whose last two path components ([Raw.add]) are the
   same.  Maps each such suffix to the setting last given for it. *)
let loopify_suffix_table : bool CString.Map.t ref =
  Summary.ref CString.Map.empty ~name:"CraneExtrLoopifySuffix"

let loopify_key = function
  | GlobRef.ConstRef c -> Some (key_suffix 2 (KerName.to_string (Constant.user c)))
  | _ -> None

(** Determines whether a function should be loopified: forced on/off per
    function (exactly, then by the two-component suffix of
    {!loopify_suffix_table}), then [default], then the global [Crane Loopify]
    setting. *)
let should_loopify ?default r =
  let yes, no = !loopify_table in
  if Core.Ref.User.Set.mem r yes then
    true
  else if Core.Ref.User.Set.mem r no then
    false
  else
    match Option.bind (loopify_key r) (fun k -> CString.Map.find_opt k !loopify_suffix_table) with
    | Some b -> b
    | None -> ( match default with Some d -> d | None -> loopify () )

(* The methods generated on inductive [r]: loopified by default, except on a
   coinductive, whose recursion sits under a lazy thunk. *)
let loopifies_methods_of r = should_loopify ~default:(not (is_coinductive r)) r

(* Whether the method made from function [r] is loopified, when its
   inductive's methods are: unless [r]'s own setting says otherwise. *)
let loopifies_method r = should_loopify ~default:true r

let add_loopify_entries b l =
  let f b = if b then Core.Ref.User.Set.add else Core.Ref.User.Set.remove in
  let y, n = !loopify_table in
  loopify_table := (List.fold_right (f b) l y, List.fold_right (f (not b)) l n);
  List.iter
    (fun r ->
      Option.iter
        (fun k -> loopify_suffix_table := CString.Map.add k b !loopify_suffix_table)
        (loopify_key r))
    l

let loopify_extraction : bool * GlobRef.t list -> obj =
  declare_object
  @@ superglobal_object
       "Crane Extraction Loopify"
       ~cache:(fun (b, l) -> add_loopify_entries b l)
       ~subst:
         (Some
            (fun (s, (b, l)) ->
              (b, List.map (fun x -> fst (subst_global s x)) l) ) )
       ~discharge:(fun x -> Some x)

let extraction_loopify b l =
  let refs = List.map Smartlocate.global_with_alias l in
  List.iter
    (fun r ->
      match r with
      | GlobRef.ConstRef _ -> ()
      | _ -> error_constant r )
    refs;
  Lib.add_leaf (loopify_extraction (b, refs))

let reset_loopify : unit -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Reset Extraction Loopify"
       ~cache:(fun () ->
         loopify_table := empty_loopify_table;
         loopify_suffix_table := CString.Map.empty)
       ~subst:None

let reset_extraction_loopify () = Lib.add_leaf (reset_loopify ())

(* GlobRef of the top-level declaration currently being translated, when known.
   Reuse and loopify rewrite the same tail-recursive-modulo-cons match, so they
   must not both fire on one declaration.  Loopify is applied per declaration
   ({!should_loopify}), so the reuse gates ask the same
   per-declaration question here instead of consulting the global flag, which
   would disable reuse everywhere as soon as loopify is set globally. *)
let current_decl_ref : GlobRef.t option ref = ref None

let reuse_loopify_ok () =
  match !current_decl_ref with
  | Some r -> not (should_loopify r)
  | None -> not (loopify ())

(* Run [f] with [current_decl_ref] set to [r], restoring it afterwards. *)
let with_decl_ref r f =
  let saved = !current_decl_ref in
  current_decl_ref := Some r;
  let restore () = current_decl_ref := saved in
  ( try
      let res = f () in
      restore ();
      res
    with e ->
      restore ();
      raise e )

(* This option enables the Perceus-style reuse pass: at a match on an owned,
   uniquely-owned (use_count()==1 at runtime) recursive value whose arm rebuilds
   a same-type constructor, the matched cell is reused in place instead of
   allocated afresh. Off by default (opt-in); the runtime uniqueness check is the
   correctness backstop. *)
let {Goptions.get = reuse} =
  declare_bool_option_and_ref ~key:["Crane"; "Reuse"] ~value:false ()

(* Per-function reuse/noreuse table. First set = force-reuse, second = force-off. *)

let empty_reuse_table = (Core.Ref.User.Set.empty, Core.Ref.User.Set.empty)

let reuse_table = Summary.ref empty_reuse_table ~name:"CraneExtrReuse"

(** Whether reuse should fire for a function: forced on/off per function,
    else the global [Crane Reuse] setting. *)
let should_reuse r =
  let yes, no = !reuse_table in
  if Core.Ref.User.Set.mem r yes then
    true
  else if Core.Ref.User.Set.mem r no then
    false
  else
    reuse ()

(** {!should_reuse} of the declaration being generated
    ({!current_decl_ref}); outside any declaration, the global setting. *)
let reuse_here () =
  match !current_decl_ref with
  | Some r -> should_reuse r
  | None -> reuse ()

(** Whether some function may reuse: the global setting, or a [Crane Reuse]
    naming one. *)
let reuse_anywhere () = reuse () || not (Core.Ref.User.Set.is_empty (fst !reuse_table))

let add_reuse_entries b l =
  let f b = if b then Core.Ref.User.Set.add else Core.Ref.User.Set.remove in
  let y, n = !reuse_table in
  reuse_table := (List.fold_right (f b) l y, List.fold_right (f (not b)) l n)

let reuse_extraction : bool * GlobRef.t list -> obj =
  declare_object
  @@ superglobal_object
       "Crane Extraction Reuse"
       ~cache:(fun (b, l) -> add_reuse_entries b l)
       ~subst:
         (Some
            (fun (s, (b, l)) ->
              (b, List.map (fun x -> fst (subst_global s x)) l) ) )
       ~discharge:(fun x -> Some x)

let extraction_reuse b l =
  let refs = List.map Smartlocate.global_with_alias l in
  List.iter
    (fun r ->
      match r with
      | GlobRef.ConstRef _ -> ()
      | _ -> error_constant r )
    refs;
  Lib.add_leaf (reuse_extraction (b, refs))

let reset_reuse : unit -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Reset Extraction Reuse"
       ~cache:(fun () -> reuse_table := empty_reuse_table)
       ~subst:None

let reset_extraction_reuse () = Lib.add_leaf (reset_reuse ())

(* --- Arena extraction ------------------------------------------------ *)

(* Arena allocation is a runtime property of whether a [crane::arena_scope] is
   open, not a compile-time property of a type.  [Set Crane Arena] decides
   only whether the arena-aware factory is emitted at all ({!arena_enabled});
   [Crane NoArena <ind>] is a per-type opt-out, so a type can be excluded from
   ever bump-allocating even when a scope happens to be open (see
   [no_arena_table] / [should_use_arena_at_runtime] below). *)

(* --- Non-atomic reference counting ----------------------------------- *)

(* This option swaps the recursive-field smart pointer from [std::shared_ptr]
   (atomic refcount) to [crane::rc] (non-atomic, single-allocation).  Sound only
   for single-threaded extracted code, which is Crane's clone-at-boundary model.
   Global string swap via [Unit_plan.Cpp_state.sn]; opt-in, default off.

   This is what the user *asked for*; what the unit actually gets is
   [non_atomic_rc] below, which withholds the swap from a unit that runs on
   several threads.  Outside this file the request is read only by analyses of the
   whole program, which no unit's concurrency may change (see table.mli),
   such as [Core_plan.Escape.is_reuse_scrutinee]'s program-wide ownership summary. *)
let {Goptions.get = non_atomic_rc_requested} =
  declare_bool_option_and_ref ~key:["Crane"; "NonAtomicRc"] ~value:false ()

(* [Set Crane SingleThreaded]: the program uses Crane values from one thread
   at a time, so the runtime's block heap is one global rather than one per
   thread -- on Darwin every thread-local access is a call, and every
   allocation and free made one.  A promise, like NonAtomicRc, and withheld
   from a unit that runs on several threads. *)
let {Goptions.get = single_threaded_requested} =
  declare_bool_option_and_ref ~key:["Crane"; "SingleThreaded"] ~value:false ()

(* --- Tagged unions ---------------------------------------------------- *)

(* [Set Crane FastVariant] stores an inductive's alternatives in
   [crane::variant] (crane_variant.h) rather than [std::variant]: the same
   interface, with copies, moves and destructions as inline switches instead
   of libc++'s dispatch tables.  Opt-in, because an extracted type's [v()]
   then answers to [crane::holds_alternative]/[crane::get]/[crane::get_if],
   and code matching on it with the [std::] functions has to follow.  The BDE
   flavor keeps [bsl::variant]. *)
let {Goptions.get = fast_variant_requested} =
  declare_bool_option_and_ref ~key:["Crane"; "FastVariant"] ~value:false ()

let fast_variant () = fast_variant_requested () && not (String.equal (std_lib ()) "BDE")

(* [Set Crane SharedVariant] stores a recursive inductive's values as shared
   blocks ([crane::shared_variant]), its recursive fields as the values
   themselves ([crane::shared_box]).  See [is_shared_variant]. *)
let {Goptions.get = shared_variant_requested} =
  declare_bool_option_and_ref ~key:["Crane"; "SharedVariant"] ~value:false ()

let shared_variant () = shared_variant_requested () && not (String.equal (std_lib ()) "BDE")

(* --- Boxed fields ----------------------------------------------------- *)

(* [Set Crane BoxedFields] stores a constructor field whose type is an
   inductive behind the smart pointer recursive fields already use, so
   copying, moving or destroying the outer value stops at the field instead
   of walking the value nested in it.  OCaml's own representation: a field
   holding another inductive is a pointer.  Opt-in, because the field's
   type, as a structured binding sees it, is then the pointer. *)
let {Goptions.get = boxed_fields} =
  declare_bool_option_and_ref ~key:["Crane"; "BoxedFields"] ~value:false ()

(* --- Scoped-arena master switch -------------------------------------- *)

(* [Set Crane Arena] turns on the runtime scoped-arena machinery for a whole
   extraction unit.  It does NOT change any type's representation (every
   recursive field stays the ordinary [std::shared_ptr] / [crane::rc]); it only
   decides which *factory* the generated recursive-field constructor calls:

   - off (default): the plain [std::make_shared] / [crane::make_rc], and the
     generated code pulls in no arena runtime at all -- byte-for-byte ordinary
     smart-pointer C++.  This keeps the Crane runtime minimal for programs that
     never use an arena.
   - on: the runtime-arena-aware factory ([crane::arena_make_shared] /
     [crane::rc<T>::make], see [Alloc_arena_scoped]), which bump-allocates from the
     ambient [crane::arena_scope] when one is open and is otherwise exactly
     make_shared/make_rc.  Copying is O(1) either way, so there is still no
     deep-copy path -- the flag only gates the factory, never the layout.

   Because it only swaps the factory (not the pointer type), no type ever
   needs a deep clone to move between the arena and the heap. *)
let {Goptions.get = arena_enabled} =
  declare_bool_option_and_ref ~key:["Crane"; "Arena"] ~value:false ()

(* Per-inductive NoArena opt-out table.  Membership means "never
   bump-allocate this type's nodes even when an arena scope is open" -- for
   types with program-lifetime identity requirements or a comparator/hash that
   assumes stable heap addresses across scope boundaries.  Backed by a
   Core.Ref.User.Set plus a canonical-path 2-component suffix match
   ({!no_arena_suffix_table}), so functor-internal directives still match. *)

let empty_no_arena_table = Core.Ref.User.Set.empty

let no_arena_table = Summary.ref empty_no_arena_table ~name:"CraneExtrNoArena"

(* Canonical-path string key for an inductive, used as a suffix-matching
   fallback below -- mirrors [guard_compare_key_string] but for [IndRef]
   (a functor-internal recursive type directive-named via one grammar's
   instantiation needs to match [should_use_arena_at_runtime] queries made
   later against the functor-body template's own copy of the same inductive;
   see [key_suffix]/[find_guard_compare] for the identical problem already
   solved for [Crane Guard Compare]). *)
let arena_ref_key_string = function
  | GlobRef.IndRef (mind, i) ->
    Some (Names.KerName.to_string (Names.MutInd.canonical mind) ^ "#" ^ string_of_int i)
  | GlobRef.ConstRef _ | GlobRef.VarRef _ | GlobRef.ConstructRef _ -> None

(* Plain (non-[Summary]-tracked) ref, for the same reason as
   [guard_compare_table]: a functor-internal [Crane NoArena <ind>] directive's
   registration must survive [End F.]'s rollback of [Summary]-tracked state
   introduced while the functor body is open. *)
let no_arena_suffix_table : unit CString.Map.t ref = ref CString.Map.empty

(** Whether an inductive's recursive-field factory should contain the runtime
    [in_arena_scope()] branch.  True for every type except those explicitly
    opted out via [Crane NoArena]: those always take the plain heap path.
    Exact-[GlobRef] miss falls back to a canonical-path 2-component suffix
    match against registered exclusions. *)
let should_use_arena_at_runtime r =
  if Core.Ref.User.Set.mem r !no_arena_table then false
  else
    match arena_ref_key_string r with
    | None -> true
    | Some key ->
      let suffix = key_suffix 2 key in
      not (CString.Map.exists (fun k () -> key_suffix 2 k = suffix)
             !no_arena_suffix_table)

let add_no_arena_entries l =
  no_arena_table := List.fold_right Core.Ref.User.Set.add l !no_arena_table;
  List.iter
    (fun r ->
      match arena_ref_key_string r with
      | None -> ()
      | Some key -> no_arena_suffix_table := CString.Map.add key () !no_arena_suffix_table )
    l

let no_arena_extraction : GlobRef.t list -> obj =
  declare_object
  @@ superglobal_object
       "Crane Extraction NoArena"
       ~cache:(fun l -> add_no_arena_entries l)
       ~subst:
         (Some
            (fun (s, l) -> List.map (fun x -> fst (subst_global s x)) l) )
       ~discharge:(fun x -> Some x)

let extraction_no_arena l =
  let refs = List.map Smartlocate.global_with_alias l in
  List.iter
    (fun r ->
      match r with
      | GlobRef.IndRef _ -> ()
      | _ -> error_inductive r )
    refs;
  Lib.add_leaf (no_arena_extraction refs)

(* --- Guard Compare --------------------------------------------------- *)

(* Keyed by the constant's printable kernel-name path (dirpath + label), NOT
   by [GlobRef.t]/[KerName.t] equality: a functor-internal definition guarded
   from inside its own module (e.g. via a self-reference during the functor
   body's own elaboration) prints an identical path to, but carries a
   different internal kernel-name discriminator than, the same constant as
   later re-resolved by Crane's codegen (which sees it via the module's
   external/extraction-time-elaborated copy) -- confirmed via debug tracing:
   both resolve to the same [Constant.canonical] printed string, yet neither
   [Core.Ref.Can.Map] (canonical-KerName-based) nor [Core.Ref.User.Map] (user-KerName-based)
   report a match. String-keying on the canonical path collapses these two
   while still requiring an exact dirpath+label match, so two same-named
   constants in different modules stay distinct (keying by label alone would
   collide them). *)
let guard_compare_key_string = function
  | GlobRef.ConstRef c -> Some (Names.KerName.to_string (Names.Constant.canonical c))
  | GlobRef.VarRef _ | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> None

(* Plain (non-[Summary]-tracked) ref: functor-body-internal registrations
   must survive [End F.], which rolls back [Summary]-tracked state introduced
   while a functor body is open (mirroring section-discharge semantics) --
   confirmed via debug tracing showing the self-registered entry vanish from
   a [Summary.ref]-backed table by the time codegen looks it up, while entries
   added by the (post-rollback) [~subst] re-registration for each instantiation
   survive. A plain ref is not subject to that rollback. *)
let guard_compare_table : GlobRef.t CString.Map.t ref = ref CString.Map.empty

let add_guard_compare fn_ref ctor_ref =
  match guard_compare_key_string fn_ref with
  | None -> ()
  | Some key ->
    guard_compare_table := CString.Map.add key ctor_ref !guard_compare_table

(* A functor-internal self-reference (e.g. the guard directive's own target,
   registered from inside the functor body it guards) never survives as a
   persistent library object across [End F.] -- Coq's module system discharges
   it the same way a Section would, and since this happens before the
   surrounding file's [.vo] is even written, no amount of [Summary]-tracking
   or [~cache]/[~subst] plumbing can make it reappear when that [.vo] is later
   [Require]d from a different [coqc] process (confirmed via debug tracing:
   the self-registration key is entirely absent from the table by the time
   any other process looks it up, even though [add_guard_compare] visibly
   fired for it during the defining file's own compilation). What DOES
   survive across process/.vo boundaries are the [~subst]-rewritten
   per-instantiation copies (e.g. one per grammar applying the functor),
   which are ordinary top-level module-application objects, not functor-body-
   internal ones. Since every such copy is produced by substituting the same
   generic definition, they all share the identical trailing
   "OuterModule.function" suffix (e.g. "SllSubparserAsUOT.compare") that the
   original [Crane Guard Compare] directive named. So: if the exact
   (functor-internal) key isn't found, fall back to matching by that 2-label
   suffix against whatever instantiated copies did survive -- and only trust
   the fallback if every match agrees on the same guard constructor, to avoid
   silently guarding an unrelated same-named function. *)
let find_guard_compare r =
  match guard_compare_key_string r with
  | None -> None
  | Some key ->
    (match CString.Map.find_opt key !guard_compare_table with
     | Some _ as found -> found
     | None ->
       let suffix = key_suffix 2 key in
       let matches =
         CString.Map.fold
           (fun k v acc -> if key_suffix 2 k = suffix then v :: acc else acc)
           !guard_compare_table []
       in
       (match matches with
        | [] -> None
        | v :: rest when List.for_all (fun v' -> Names.GlobRef.CanOrd.equal v v') rest -> Some v
        | _ -> None))

let guard_compare_obj : GlobRef.t * GlobRef.t -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Guard Compare"
       ~cache:(fun (fn_ref, ctor_ref) -> add_guard_compare fn_ref ctor_ref)
       ~subst:
         (Some
            (fun (s, (fn_ref, ctor_ref)) ->
              (fst (subst_global s fn_ref), fst (subst_global s ctor_ref)) ))

let extract_guard_compare fn_qualid ctor_qualid =
  check_inside_section ();
  let fn_ref = Smartlocate.global_with_alias fn_qualid in
  let ctor_ref = Smartlocate.global_with_alias ctor_qualid in
  ( match fn_ref with
  | GlobRef.ConstRef _ -> ()
  | _ -> error_constant ?loc:fn_qualid.CAst.loc fn_ref );
  Lib.add_leaf (guard_compare_obj (fn_ref, ctor_ref))

(* Allows to print a comment at the beginning of the output files *)
let {Goptions.get = file_comment} =
  declare_string_option_and_ref
    ~key:["Crane"; "Extraction"; "File"; "Comment"]
    ~value:""
    ()

(** {2 Crane Extraction Lang} *)

type lang = Cpp

let lang_ref = Summary.ref Cpp ~name:"CraneExtrLang"

let lang () = !lang_ref

let extr_lang : lang -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Extraction Lang"
       ~cache:(fun l -> lang_ref := l)
       ~subst:None

let extraction_language x = Lib.add_leaf (extr_lang x)

(** {2 Crane Extraction Inline/NoInline} *)

(* Keyed canonically, as [customs] is: inlining a definition inlines it
   under every name it is reached by. *)
let empty_inline_table = (Core.Ref.Can.Set.empty, Core.Ref.Can.Set.empty)

let inline_table = Summary.ref empty_inline_table ~name:"CraneExtrInline"

(* A typed-mapped type and its constructors are inline ({!Mapping_plan}). *)
let to_inline r =
  Core.Ref.Can.Set.mem r (fst !inline_table) || Mapping_plan.is_mapped r || Mapping_operation.is_operation_head r

(* Callback registration: each registered constant, mapped to the alias it is
   exported under, if one was given. *)
let empty_callback_map = Core.Ref.User.Map.empty

let callback_map = Summary.ref empty_callback_map ~name:"CraneExtrCallback"

let to_keep r = Core.Ref.Can.Set.mem r (snd !inline_table)

let add_inline_entries b l =
  let f b = if b then Core.Ref.Can.Set.add else Core.Ref.Can.Set.remove in
  let i, k = !inline_table in
  inline_table := (List.fold_right (f b) l i, List.fold_right (f (not b)) l k)

(* Adds the qualid_ref and alias opt to the callback_map. *)
let add_callback_entry alias_opt qualid_ref =
  callback_map := Core.Ref.User.Map.add qualid_ref alias_opt !callback_map

(* Registration of operations for rollback. *)

let inline_extraction : bool * GlobRef.t list -> obj =
  declare_object
  @@ superglobal_object
       "Crane Extraction Inline"
       ~cache:(fun (b, l) -> add_inline_entries b l)
       ~subst:
         (Some
            (fun (s, (b, l)) ->
              (b, List.map (fun x -> fst (subst_global s x)) l) ) )
       ~discharge:(fun x -> Some x)

let callback_extraction : string option * GlobRef.t -> obj =
  declare_object
  @@ superglobal_object
       "Crane Extraction Callback"
       ~cache:(fun (alias, x) -> add_callback_entry alias x)
       ~subst:(Some (fun (s, (alias, x)) -> (alias, fst (subst_global s x))))
       ~discharge:(fun x -> Some x)

(* Grammar entries. *)

let extraction_inline b l =
  let refs = List.map Smartlocate.global_with_alias l in
  List.iter
    (fun r ->
      match r with
      | GlobRef.ConstRef _ -> ()
      | _ -> error_constant r )
    refs;
  Lib.add_leaf (inline_extraction (b, refs))

(* Printing part *)

let print_extraction_inline () =
  let i, n = !inline_table in
  let i' =
    Core.Ref.Can.Set.filter
      (function
        | GlobRef.ConstRef _ -> true
        | _ -> false )
      i
  in
  str "Extraction Inline:"
  ++ fnl ()
  ++ Core.Ref.Can.Set.fold
       (fun r p -> p ++ str "  " ++ safe_pr_long_global r ++ fnl ())
       i'
       (mt ())
  ++ str "Extraction NoInline:"
  ++ fnl ()
  ++ Core.Ref.Can.Set.fold
       (fun r p -> p ++ str "  " ++ safe_pr_long_global r ++ fnl ())
       n
       (mt ())

(* Reset part *)

let reset_inline : unit -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Reset Extraction Inline"
       ~cache:(fun () -> inline_table := empty_inline_table)
       ~subst:None

let reset_callback : unit -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Reset Extraction Callback"
       ~cache:(fun () -> callback_map := empty_callback_map)
       ~subst:None

let reset_extraction_inline () = Lib.add_leaf (reset_inline ())

let reset_extraction_callback () = Lib.add_leaf (reset_callback ())

(** {2 Crane Extraction Implicit} *)

let safe_implicit = my_bool_option "SafeImplicits" true

let err_or_warn_remaining_implicit k =
  if safe_implicit () then
    error_remaining_implicit k
  else
    warning_remaining_implicit k

type int_or_id =
  | ArgInt of int
  | ArgId of Id.t

let implicits_table = Summary.ref Core.Ref.User.Map.empty ~name:"CraneExtrImplicit"

(** Returns the set of argument positions marked as implicit for extraction of
    global reference [r]. *)
let implicits_of_global r =
  match Core.Ref.User.Map.find_opt r !implicits_table with
  | Some s -> s
  | None -> Int.Set.empty

(* An operation mapping binds its arguments to the binders Crane retains,
   which these positions take away. *)
let () = Mapping_discovery.implicit_positions := implicits_of_global

(** Register implicit argument positions for a global reference by index or
    name. *)
let add_implicits r l =
  let names = argnames_of_global r in
  let n = List.length names in
  let add_arg s = function
    | ArgInt i ->
      if 1 <= i && i <= n then
        Int.Set.add i s
      else
        err
          ( int i
          ++ str " is not a valid argument number for "
          ++ safe_pr_global r )
    | ArgId id ->
    try
      let i = List.index Name.equal (Name id) names in
      Int.Set.add i s
    with Not_found ->
      err (str "No argument " ++ Id.print id ++ str " for " ++ safe_pr_global r)
  in
  let ints = List.fold_left add_arg Int.Set.empty l in
  implicits_table := Core.Ref.User.Map.add r ints !implicits_table

(* Registration of operations for rollback. *)

let implicit_extraction : GlobRef.t * int_or_id list -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Extraction Implicit"
       ~cache:(fun (r, l) -> add_implicits r l)
       ~subst:(Some (fun (s, (r, l)) -> (fst (subst_global s r), l)))

(* Grammar entries. *)

let extraction_implicit r l =
  check_inside_section ();
  Lib.add_leaf (implicit_extraction (Smartlocate.global_with_alias r, l))

(** {2 Crane Extraction Blacklist of filenames not to use while extracting} *)

let blacklist_table = Summary.ref Id.Set.empty ~name:"CraneExtrBlacklist"

let modfile_ids = ref Id.Set.empty

let modfile_mps = ref ModPath.Map.empty

let reset_modfile () =
  modfile_ids := !blacklist_table;
  modfile_mps := ModPath.Map.empty

let () = on_reset reset_modfile

(** Convert a module file to its output filename, avoiding blacklisted names via
    de-duplication. *)
let string_of_modfile mp =
  match ModPath.Map.find_opt mp !modfile_mps with
  | Some s -> s
  | None ->
    let id = Id.of_string (raw_string_of_modfile mp) in
    let id' = next_ident_away id !modfile_ids in
    let s' = Id.to_string id' in
    modfile_ids := Id.Set.add id' !modfile_ids;
    modfile_mps := ModPath.Map.add mp s' !modfile_mps;
    s'

(** Claim [s] against {!string_of_modfile}, so that a file of that name is
    emitted under a fresh one.  This is the backend's own claim rather than the
    user's {!extraction_blacklist}: something the file declares is already
    emitted under [s], and the file has to give way. *)
let reserve_modfile_name s =
  modfile_ids := Id.Set.add (Id.of_string (String.capitalize_ascii s)) !modfile_ids

let reserved_c_header_basenames =
  [ "string"; "locale"; "signal"; "complex"; "memory"; "random";
    "utility"; "limits"; "float"; "assert"; "errno"; "math";
    "setjmp"; "stdarg"; "stddef"; "stdio"; "stdlib"; "time";
    "ctype"; "wchar"; "wctype"; "fenv"; "inttypes"; "stdint";
    "uchar" ]

let escape_reserved_filename s =
  if List.exists (fun h ->
       String.lowercase_ascii s = h) reserved_c_header_basenames
  then s ^ "_"
  else s

(** Compute the full output file path for a module, preserving the original
    capitalization of the first character. Escapes names that would collide with
    C standard headers on case-insensitive filesystems. *)
let file_of_modfile mp =
  let s0 =
    match mp with
    | MPfile f -> Id.to_string (List.hd (DirPath.repr f))
    | _ -> assert false
  in
  let base = String.mapi (fun i c -> if i = 0 then s0.[0] else c) (string_of_modfile mp) in
  escape_reserved_filename base

(** Like {!file_of_modfile} but without filename escaping — returns the base
    name suitable for use as a C++ namespace identifier. *)
let ns_of_modfile mp =
  let s0 =
    match mp with
    | MPfile f -> Id.to_string (List.hd (DirPath.repr f))
    | _ -> assert false
  in
  String.mapi (fun i c -> if i = 0 then s0.[0] else c) (string_of_modfile mp)

let add_blacklist_entries l =
  blacklist_table :=
    List.fold_right
      (fun s -> Id.Set.add (Id.of_string (String.capitalize_ascii s)))
      l
      !blacklist_table

(* Registration of operations for rollback. *)

let blacklist_extraction : string list -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Extraction Blacklist"
       ~cache:add_blacklist_entries
       ~subst:None

(* Grammar entries. *)

let extraction_blacklist l =
  let l = List.rev l in
  Lib.add_leaf (blacklist_extraction l)

(* Printing part *)

let print_extraction_blacklist () =
  prlist_with_sep fnl Id.print (Id.Set.elements !blacklist_table)

(* Reset part *)

let reset_blacklist : unit -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Reset Extraction Blacklist"
       ~cache:(fun () -> blacklist_table := Id.Set.empty)
       ~subst:None

let reset_extraction_blacklist () = Lib.add_leaf (reset_blacklist ())

(** {2 Customs a unit writes} *)

(* The customs the unit's files write, planned from what was generated ahead
   of them: the unit includes their imports.  [None] until planned. *)
let written_refs = ref None

let plan_written_customs s = written_refs := Some s
let written_customs () = Option.default Core.Ref.User.Set.empty !written_refs

let () =
  on_reset (fun () ->
      written_refs := None )

let () = register_census "written_customs" (fun () -> Core.Ref.User.Set.cardinal (written_customs ()))

(* The command that records a custom. *)
let custom_command = function
  | Monad_spelling _ -> "Crane Extract Monad"
  | Skipped -> "Crane Extract Skip"
  | Void_ghost -> "Crane Extract Void"

(* Fires when a global already recorded by one command is recorded by a
   different one: the later wins.  Identical re-registration (the same
   command reached through a transitive import) is not reported. *)
let warn_overlapping_mapping =
  CWarnings.create
    ~name:"crane-overlapping-mapping"
    ~category:CWarnings.CoreCategories.extraction
    (fun (r, old_c, new_c) ->
      strbrk "Crane: " ++ safe_pr_global r ++ strbrk " is recorded by " ++ str (custom_command old_c)
      ++ strbrk (match old_c, new_c with Monad_spelling _, Monad_spelling _ -> " with another spelling" | _ -> "")
      ++ strbrk " and now by " ++ str (custom_command new_c) ++ strbrk "; the later wins.")

let add_custom r c =
  (match Core.Ref.Can.Map.find_opt r !customs with
  | Some old when old <> c -> warn_overlapping_mapping (r, old, c)
  | _ -> ());
  customs := Core.Ref.Can.Map.add r c !customs

let has_no_spelling r =
  match Core.Ref.Can.Map.find_opt r !customs with Some (Skipped | Void_ghost) -> true | _ -> false

(** Whether [r1] and [r2] are inductive types declared in the same mutual
    block ([tree] and [forest] of an [Inductive tree ... with forest ...]).
    Such siblings are generated together into one enclosing scope, so a
    reference from one to the other needs no qualification. *)
let same_mutual_block r1 r2 =
  match (r1, r2) with
  | GlobRef.IndRef (m1, _), GlobRef.IndRef (m2, _) -> MutInd.CanOrd.equal m1 m2
  | _ -> false

(** The constant the environment holds for [r]: its canonical name.  A
    mapping is found by the canonical name, so a reference may reach one
    under a user name the environment does not know
    ({!Core_passes.Functor_argument_members}). *)
let canonical_constant = function
  | GlobRef.ConstRef c -> GlobRef.ConstRef (Constant.make1 (Constant.canonical c))
  | r -> r

(* Custom: a legacy mapping, or a typed one ([TypeMapping]): the
   head of a mapped type or a constructor of one.  Where the content of the
   mapping is read, the typed plan answers first ({!custom_text}). *)
let is_custom r =
  Core.Ref.Can.Map.mem r !customs || Mapping_plan.is_mapped r || Mapping_operation.is_operation_head r

(** Whether [r] is an inductive with one constructor none of whose fields
    survives extraction -- a type class holding only types, [ST.Refs]: its one
    value says nothing, so a function need not be passed it.  Not a mapped
    type, whose C++ spelling the mapping decides. *)
let is_content_free_singleton r =
  match r with
  | GlobRef.IndRef (kn, i) when not (is_custom r) -> (
    try
      let p = (unsafe_lookup_ind kn).packets.(i) in
      (not p.logical) && p.signature = []
      && Array.length p.constructor_argument_types = 1
      && List.for_all (function Core.Type.Erased _ -> true | _ -> false) p.constructor_argument_types.(0)
    with Not_found | Invalid_argument _ -> false )
  | _ -> false

(* The text a typed-mapped global stands for: a constructor's build
   template, or the canonical type in the legacy type vocabulary for the
   readers that reason about a type's text (the type itself is built
   structurally, {!Cpp_passes.Erasure}). *)
let typed_custom_text r =
  if Mapping_operation.is_operation_head r then Some (Mapping_operation.text (Mapping_operation.find r))
  else if not (Mapping_plan.is_mapped r) then None
  else
    match r with
    | GlobRef.ConstructRef k ->
      Some
        ( match Mapping_operation.statements r with
        | Some body -> Mapping_term.text_of_statements body
        | None -> Mapping_plan.constructor_template k )
    | _ -> Some (Mapping_plan.type_text (Mapping_plan.find r))

(** Whether an inductive packet is generated as a flat struct -- its one
    constructor's fields directly, with no variant: an ordinary inductive
    (records and classes are generated otherwise), not custom, not
    coinductive, not in a mutual block, with exactly one constructor, not an
    enum (an unparameterised nullary constructor), and no field mentioning the
    inductive itself.  The generator writes the struct by this. *)
let is_flat_inductive_packet kn (ind : Core.Inductive.t) i =
  try
    let p = ind.packets.(i) in
    let ordinary = match ind.kind with Core.Inductive.Kind.Inductive -> true | _ -> false in
    let (_, num_param_vars) = ind_param_vars ind p in
    let is_enum =
      Array.for_all (fun tys -> tys = []) p.constructor_argument_types && num_param_vars = 0
    in
    let has_self_ref =
      Array.exists
        (List.exists (type_mentions_kn ~packet_idx:i ~descend_arr:false kn))
        p.constructor_argument_types
    in
    ordinary
    && (not (is_custom (GlobRef.IndRef (kn, i))))
    && Array.length ind.packets = 1
    && Array.length p.constructor_argument_types = 1
    && (not is_enum)
    && not has_self_ref
  with Invalid_argument _ | Failure _ -> false

(** Check if [r] is a flat inductive.  First checks the flat-inductives
    registry (populated by [Emit.Files.prepare_structure] before rendering).  If not found
    there — which can happen for functor-parameterized inductives whose
    module-path kn differs across instantiation sites — falls back to
    looking up the Core inductive in the inductives cache and running the same
    structural check used in [gen_ind_header_v2]. *)
let is_flat_inductive r =
  if is_flat_inductive_registered r then true
  else
    match r with
    | GlobRef.IndRef (kn, i) ->
      ( match Mindmap_env.find_opt kn !inductives with
      | Some (_, ind) -> is_flat_inductive_packet kn ind i
      | None -> false )
    | _ -> false

(** Whether the [i]th packet of [ind] is stored as a shared variant: under
    [Set Crane SharedVariant], an ordinary inductive Crane declares itself
    that is recursive, mutually or not, or that is a tagged union (not a flat
    struct) with a constructor holding something.  A value of it is one word,
    so copying one is a count bump where an inline value is copied field by
    field -- a sum nested in a sum, as an itree's events are, all of them; a
    field holding an inductive of its block -- itself or a sibling, directly
    or inside a container's element type -- is a slot holding a value, and
    building a node shares its children's blocks.  Building a constructor
    with fields allocates, as OCaml's does. *)
let is_shared_variant_packet kn (ind : Core.Inductive.t) i =
  shared_variant ()
  &&
  try
    let p = ind.packets.(i) in
    let fields = List.concat (Array.to_list p.constructor_argument_types) in
    let holds_something () =
      (not (is_flat_inductive_packet kn ind i))
      && List.exists (function Core.Type.Erased _ -> false | _ -> true) fields
    in
    (match ind.kind with Core.Inductive.Kind.Inductive -> true | _ -> false)
    && (not (is_custom (GlobRef.IndRef (kn, i))))
    && (List.exists (type_mentions_kn ~descend_arr:false kn) fields || holds_something ())
  with _ -> false

(* Registered by [Core_plan.Structure] before anything is rendered, so the
   type's own declaration and every slot that holds it agree -- the [.cpp] is
   printed before the [.h], and an answer worked out at each site from
   whatever the inductive cache held then did not. *)
let (_, add_shared_variant, is_shared_variant_registered) =
  make_refset_can ~name:"shared_variants" ()

let is_shared_variant r =
  shared_variant () && is_shared_variant_registered (type_alias_head r)

let is_inline_custom r = is_custom r && to_inline r

(** The replacement text of the inline custom [r], read to reason about it
    rather than to write it ({!written_custom_text}). *)
let inline_custom_text r =
  if not (to_inline r) then None
  else
    match typed_custom_text r with
    | Some _ as t -> t
    | None -> custom_text_opt r

(* A structured operation's template: its text derived from the term, and
   what it does with its arguments read from the term. *)
let structured_template p t =
  let passes_through = match t with Mapping_term.Arg i -> Some i | _ -> None in
  let field = match t with Mapping_term.Member (Arg 0, (("first" | "second") as f)) -> Some f | _ -> None in
  { (Cpp_ir.Foreign.template_of_text (Mapping_operation.text p)) with
    shape = Cpp_ir.Foreign.shape ~passes_through ~field;
    passes_through;
    splices = List.init (Mapping_operation.arity p) (Mapping_term.splices t) }

(* The template of [r], performed by the statements [body] on [arity]
   arguments: a [Block], whose value is a variable they declare or assign,
   where they return one. *)
let statements_template body arity : Cpp_ir.Foreign.template =
  { text = Mapping_term.text_of_statements body;
    form = (if Mapping_term.returns body then Block else Templated);
    shape = Other;
    passes_through = None;
    splices = List.init arity (Mapping_term.statement_splices body) }

let inline_templates : Cpp_ir.Foreign.template option Core.Ref.Can.Map.t ref = State.cell State.Extraction Core.Ref.Can.Map.empty

let inline_template r =
  match Core.Ref.Can.Map.find_opt r !inline_templates with
  | Some t -> t
  | None ->
    let t =
      if Mapping_operation.is_operation_head r then
        let p = Mapping_operation.find r in
        match p.body with
        | Structured term -> Some (structured_template p term)
        | Statements body -> Some (statements_template body (Mapping_operation.arity p))
        | Text s -> Some (Cpp_ir.Foreign.template_of_text s)
        | Unsupported _ -> Some (Cpp_ir.Foreign.template_of_text "")
      else
        match (r, Mapping_operation.statements r) with
        | GlobRef.ConstructRef k, Some body ->
          Some (statements_template body (Inductiveops.constructor_nrealargs (Global.env ()) k))
        | _ -> Option.map Cpp_ir.Foreign.template_of_text (inline_custom_text r)
    in
    inline_templates := Core.Ref.Can.Map.add r t !inline_templates;
    t

(* An operation mapping's call supplies one argument per retained runtime
   binder, whether its template names it or not (an [Ignore] argument is
   not named); a text's arguments stop at the last it names. *)
let inline_custom_arity r =
  if Mapping_operation.is_operation_head r then Some (Mapping_operation.arity (Mapping_operation.find r))
  else Option.map (fun (t : Cpp_ir.Foreign.template) -> List.length t.splices) (inline_template r)

let is_mapped_operation r = Mapping_operation.is_operation_head r

let text_value_type (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Type.t option =
  let hole : Cpp_ir.Lowered.Type.t -> bool = function Auto | Any | Obligation _ | Erased _ -> true | _ -> false in
  let plain r =
    match r with
    | GlobRef.ConstructRef _ -> Mapping_plan.is_mapped r
    | r when Mapping_operation.is_operation_head r ->
      let op = Mapping_operation.find r in
      op.result = Mapping_descriptor.Return_value && op.result_view = None
    | _ -> false
  in
  match e with
  | Call ({yields = Typed t; _}, Entity (r, _, Some {inline = Some _; _}), _)
    when plain r && not (Cpp_ir.Types.exists hole t) ->
    Some t
  (* A negative numeral is its emitter's literal negated: GMP's [-19_mpz]
     is an expression template over the temporary [19_mpz]. *)
  | Numeral (r, n) when Z.sign n.value < 0 && Mapping_plan.is_type_head r -> Some (Entity_application (r, [], []))
  | _ -> None

let rec duplicates_value : Cpp_ir.Lowered.Type.t -> bool = function
  | Entity_application (r, [], _) when Mapping_plan.is_type_head r ->
    (Mapping_plan.find r).copy = Mapping_descriptor.Duplicate_value
  | External (s, []) ->
    List.exists
      (fun (p : Mapping_plan.t) -> p.copy = Mapping_descriptor.Duplicate_value && String.equal (Mapping_plan.type_text p) s)
      (Mapping_plan.compiled ())
  | Const t | In_namespace (_, t) -> duplicates_value t
  | _ -> false

let rec may_be_proxy (e : Cpp_ir.Lowered.Expr.t) =
  match e with
  | Mapped_operation (_, e) -> may_be_proxy e
  | Foreign (_, fr) -> Option.cata duplicates_value false fr.yields || List.exists may_be_proxy fr.values
  (* The same text before it is instantiated. *)
  | Call (_, Entity (_, _, Some {inline = Some _; _}), args) ->
    Option.cata duplicates_value false (text_value_type e) || List.exists may_be_proxy args
  | Numeral _ -> Option.cata duplicates_value false (text_value_type e)
  | _ -> false

let argument_evaluations r =
  if Mapping_operation.is_operation_head r then fun _ -> 1
  else match inline_template r with Some t -> Cpp_ir.Foreign.evaluations t | None -> fun _ -> 1

let find_callback r = Core.Ref.User.Map.find r !callback_map

let find_custom_opt r =
  match typed_custom_text r with
  | Some _ as t -> t
  | None -> custom_text_opt r

let find_custom r = match find_custom_opt r with Some s -> s | None -> raise Not_found

let check_written_custom r =
  match !written_refs with
  | Some written when Probe.checking () && not (Core.Ref.User.Set.mem r written) ->
    Probe.violation "written customs"
      (str "the custom " ++ str (kername_of_global r)
       ++ str " is written, but nothing generated ahead of the files writes it, so its imports are not included")
  | _ -> ()

let written_custom_text r =
  match find_custom_opt r with
  | Some s ->
    check_written_custom r;
    Some s
  | None -> None

(** True when [s] names a C++ scalar type that is trivially copyable.
    This covers all built-in integer, floating-point, and character types,
    their common modifiers (signed/unsigned/long/short), fixed-width aliases
    from [<cstdint>] and [<cstddef>], and [std::nullptr_t].
    Used to decide whether a custom-extracted inductive should be passed by
    value rather than by const reference.
    Whitespace-insensitive: ["unsigned"; "int"], ["unsigned  int"], etc. all match. *)
let is_trivially_copyable_cpp_name (s : string) : bool =
  (* Split on whitespace and filter empty strings. *)
  let words =
    String.split_on_char ' ' s
    |> List.filter (fun w -> String.length w > 0)
  in
  match words with
  (* Single-word types *)
  | ["bool"] | ["char"] | ["int"] | ["float"] | ["double"]
  | ["short"] | ["long"] | ["signed"] | ["unsigned"]
  | ["char8_t"] | ["char16_t"] | ["char32_t"] | ["wchar_t"]
  | ["size_t"] | ["ptrdiff_t"] | ["intptr_t"] | ["uintptr_t"]
  | ["int8_t"] | ["uint8_t"] | ["int16_t"] | ["uint16_t"]
  | ["int32_t"] | ["uint32_t"] | ["int64_t"] | ["uint64_t"]
  | ["std::nullptr_t"] | ["bsl::nullptr_t"] -> true
  (* Two-word types *)
  | ["signed"; "char"] | ["unsigned"; "char"]
  | ["signed"; "int"] | ["unsigned"; "int"]
  | ["signed"; "short"] | ["unsigned"; "short"]
  | ["signed"; "long"] | ["unsigned"; "long"]
  | ["short"; "int"] | ["long"; "int"] | ["long"; "double"]
  | ["long"; "long"] -> true
  (* Three-word types *)
  | ["signed"; "short"; "int"] | ["unsigned"; "short"; "int"]
  | ["signed"; "long"; "int"] | ["unsigned"; "long"; "int"]
  | ["long"; "long"; "int"] | ["signed"; "long"; "long"]
  | ["unsigned"; "long"; "long"] -> true
  (* Four-word types *)
  | ["signed"; "long"; "long"; "int"] | ["unsigned"; "long"; "long"; "int"] -> true
  | _ -> false

(** True when [r] is a custom-extracted inductive whose C++ representation
    is a trivially-copyable scalar (e.g. [nat] extracted to [unsigned int]).
    Such types should be passed by value, not by [const T &]. *)
let is_custom_scalar_ref (r : GlobRef.t) : bool =
  if Mapping_plan.is_type_head r then
    (* Cheap whatever the type arguments; the readers with arguments ask
       {!Mapping_plan.copies_cheaply} themselves. *)
    Mapping_plan.copies_cheaply (Mapping_plan.find r) ~argument:(fun _ -> false)
  else
  match find_custom_opt r with
  | Some s -> is_trivially_copyable_cpp_name s
  | None -> false

let reserved_global_cpp_names =
  [ "std"; "crane"; "persistent_array" ]

let escape_reserved_struct_name s =
  if List.mem s reserved_global_cpp_names then s ^ "_" else s


(* A typed container's element box ([BoxedComponent]) and destructor drain
   ([DrainWith]). *)
let find_boxed_wrapper_opt r =
  if Mapping_plan.is_type_head r then Mapping_plan.wrapper_text (Mapping_plan.find r) else None

let find_custom_drain_opt r =
  if Mapping_plan.is_type_head r then Mapping_plan.drain_text (Mapping_plan.find r) else None

(* Set of inductives that recurse *through* a boxed-element container (e.g.
   [json_value] with a [list json_value] field). Populated during inductive
   codegen; an element type that structurally mentions one of these is
   incomplete at a container-naming site and must be boxed everywhere.  A
   result of generation, not configuration: emptied at each extraction, so a
   prior run's boxing decisions don't leak into the next. *)
let boxed_recursive_inds = State.cell State.Extraction Core.Ref.User.Set.empty

let () =
  register_census "boxed_recursive_inds" (fun () ->
      Core.Ref.User.Set.cardinal !boxed_recursive_inds )

let add_boxed_recursive_ind r =
  boxed_recursive_inds := Core.Ref.User.Set.add r !boxed_recursive_inds

let is_boxed_recursive_ind r = Core.Ref.User.Set.mem r !boxed_recursive_inds

(** Extracts the inductive reference from a match pattern array by inspecting
    the first branch's constructor. Raises [Not_found] if not possible. *)
let indref_of_match pv =
  if Array.is_empty pv then raise Not_found;
  let pat = pv.(0).Core.Match.Branch.pattern in
  match pat with
  | Core.Pattern.Constructor {constructor = GlobRef.ConstructRef (ip, _); _} -> GlobRef.IndRef ip
  | _ -> raise Not_found

let inductive_match_template ip =
  if Mapping_plan.is_type_head (GlobRef.IndRef ip) then
    match Mapping_plan.match_template ip with template -> Some template | exception Not_found -> None
  else None

let find_custom_match pv =
  match indref_of_match pv with
  | GlobRef.IndRef ip -> (match inductive_match_template ip with Some template -> template | None -> raise Not_found)
  | _ -> raise Not_found

let find_custom_ctor_templates (ip : Names.inductive) =
  List.init (Mapping_plan.constructor_count ip) (fun j -> Option.get (typed_custom_text (GlobRef.ConstructRef (ip, j + 1))))

(* Printing entries *)

(** Prints the custom extraction mappings for all ConstRef entries in [ref_set],
    formatted as a section with the given title. *)
let print_constref_extractions ref_set val_lookup_f section_str =
  let i' =
    Core.Ref.User.Set.filter
      (function
        | GlobRef.ConstRef _ -> true
        | _ -> false )
      ref_set
  in
  str section_str
  ++ fnl ()
  ++ Core.Ref.User.Set.fold
       (fun r p ->
         p
         ++ str "  "
         ++ safe_pr_long_global r
         ++ str " => \""
         ++ str (val_lookup_f r)
         ++ str "\""
         ++ fnl () )
       i'
       (mt ())

let print_extraction_callback () =
  let keys = Core.Ref.User.Map.domain !callback_map in
  print_constref_extractions
    keys
    (fun r ->
      match find_callback r with
      | None -> "no custom alias"
      | Some s -> s )
    "Extraction Callbacks for Constants:"

(* Registration of operations for rollback. *)

let in_customs : GlobRef.t * custom -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane ML extractions"
       ~cache:(fun (r, c) -> add_custom r c)
       ~subst:(Some (fun (s, (r, c)) -> (fst (subst_global s r), c)))

(* Grammar entries. *)

(* Custom imports are tracked per-GlobRef rather than globally. When a [From
   "header.h"] clause appears in an extraction directive, the header is
   associated with the specific GlobRef being mapped, and [get_custom_imports]
   returns only the headers of the customs the unit's files write. This
   prevents unused mappings (e.g. PrimArray in a file that only uses
   PrimInt63) from injecting spurious #include directives. *)

let ref_imports = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneRefImports"

let add_ref_import r s =
  if not (String.is_empty s) then
    let existing =
      match Core.Ref.Can.Map.find_opt r !ref_imports with
      | Some s -> s
      | None -> StringSet.empty
    in
    ref_imports := Core.Ref.Can.Map.add r (StringSet.add s existing) !ref_imports

let ref_imports_object : GlobRef.t * string -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Ref Imports"
       ~cache:(fun (r, s) -> add_ref_import r s)
       ~subst:(Some (fun (sub, (r, s)) -> (fst (subst_global sub r), s)))

let get_ref_import_list r =
  match Core.Ref.Can.Map.find_opt r !ref_imports with
  | Some imports -> StringSet.elements imports
  | None -> Mapping_plan.headers r @ Mapping_operation.headers r

(* The imports of [refs]: their [From] clauses and their typed mappings'
   headers, a typed type head's only with [types] (a type written takes its
   headers from what is written, {!Cpp_passes.Demands}). *)
let imports_of ?(types = true) refs =
  Core.Ref.User.Set.fold
    (fun r acc ->
      let typed = if types || not (Mapping_plan.is_type_head r) then Mapping_plan.headers r else [] in
      let acc = List.fold_right StringSet.add (typed @ Mapping_operation.headers r) acc in
      match Core.Ref.Can.Map.find_opt r !ref_imports with
      | Some imports -> StringSet.union imports acc
      | None -> acc )
    refs StringSet.empty

(* The headers whose mappings put the program's values on several threads:
   [std::thread] and [std::async], BDE's [bsl::thread] and [bsl::async], and
   Crane's transactional
   memory ([stm_adapter.h], both flavours), which exists to be shared by
   threads the program's caller starts -- a hash map in TVars is called from
   many [std::thread]s of a driver that the extracted code never sees.  A
   unit whose program names a custom pulling one in runs on several threads.
   Decided from what the program names, before anything is generated, so
   every reader -- the generated code and the header's preamble -- sees one
   answer. *)
let concurrency_headers =
  ["thread"; "future"; "bsl_thread.h"; "bsl_future.h"; "stm_adapter.h"]

let runs_on_threads refs =
  StringSet.exists (fun h -> List.mem h concurrency_headers) (imports_of refs)

(* [Crane NonAtomicRc] is a promise about the extracted program: that it is
   single-threaded, so a refcount needs no atomics. A unit that reaches a
   custom extraction spelled in terms of threads or of transactional memory
   breaks that promise, and a non-atomic refcount shared between threads
   corrupts the heap. The promise is therefore not taken on trust: it holds
   only where the customs this unit's program names say it runs on one
   thread ({!concurrency_headers}).  [Crane SingleThreaded] is the same
   kind of promise and withheld the same way.  A request withheld is
   recorded, so the unit warns about it once ({!check_non_atomic_rc_request}). *)
type withheld_request = Withheld_non_atomic_rc | Withheld_single_threaded

type unit_config = {
  concurrent : bool;
  non_atomic_rc : bool;
  single_threaded : bool;
  count_rc : bool;
  withheld : withheld_request list;
}

(* The one place a request meets the unit's concurrency: every reader of
   the policy reads the answer stored here.

   [CRANE_COUNT_RC=1] swaps the shared pointer for the counting one in
   count_rc.h, so a run reports its reference-count traffic.  It is an
   environment variable rather than a vernacular flag because it is a property
   of the measurement, not of the program: the same sources are extracted twice
   and the two builds compared.  It measures the [std::shared_ptr] path only.
   A unit that asked for [Crane NonAtomicRc] keeps [crane::rc]: that flavour
   has its own count-aware codegen (the in-place reuse helpers name
   [crane::rc] outright), and substituting a different pointer under it would
   not compile. *)
let config_of ~concurrent =
  let requested_rc = non_atomic_rc_requested () and requested_heap = single_threaded_requested () in
  let non_atomic_rc = requested_rc && not concurrent in
  { concurrent;
    non_atomic_rc;
    single_threaded = requested_heap && not concurrent;
    count_rc = Sys.getenv_opt "CRANE_COUNT_RC" = Some "1" && not non_atomic_rc;
    withheld =
      (if concurrent then
         (if requested_rc then [Withheld_non_atomic_rc] else [])
         @ if requested_heap then [Withheld_single_threaded] else []
       else []) }

let unit_config ~names = config_of ~concurrent:(runs_on_threads names)
let single_threaded_config () = config_of ~concurrent:false

let check_concurrency_decided config =
  if Probe.checking () && runs_on_threads (written_customs ()) && not config.concurrent then
    Probe.violation "written customs"
      (str "the files write a custom that runs on several threads, but the customs the program names were "
       ++ str "found to need none, which is what a NonAtomicRc or SingleThreaded request is withheld by")

(* [CRANE_STAMP=1] prints, as a comment at the top of every generated file, a
   digest of the plugin binary that produced it.  Like [CRANE_COUNT_RC] it is
   an environment variable rather than a vernacular flag because it is a
   property of the measurement and not of the program.

   The question it answers is one no other check can.  A run that loads a stale
   plugin produces an artifact byte-identical to one that loads the new plugin
   and is simply unaffected by it, and certifying the [.cmxs] on disk before
   and after separates those two only by asserting that what was on disk is
   what was loaded.  The stamp makes the artifact witness its own producer, so
   [cmp]-identity across two installs means "consumed and inert" rather than
   ambiguous.

   Off by default, and deliberately so: on, it would change every committed
   test output, and a line that differs in every file is one no diff can be
   read past.  Adding a comment is print-additive by construction --- it is not
   a type, so no pass reads it and no decision turns on it --- which is exactly
   the property a measuring device has to have and that a substituted type
   cannot. *)
let stamp_build () = Sys.getenv_opt "CRANE_STAMP" = Some "1"

(* Found through findlib, which is the same resolution Rocq itself used to load
   the plugin: asking where the package is answers with the file that was
   actually loaded, rather than with a path we guessed.  Any failure to find or
   read it is reported in the stamp rather than raised --- a missing witness
   must not stop an extraction, and must not be mistaken for a present one. *)
let plugin_digest =
  lazy
    ( try
        let dir = Findlib.package_directory "rocq-crane.plugin" in
        match
          List.filter
            (fun f -> Filename.check_suffix f ".cmxs")
            (Array.to_list (Sys.readdir dir))
        with
        | [f] -> Digest.to_hex (Digest.file (Filename.concat dir f))
        | [] -> "no-cmxs-found"
        | _ :: _ -> "ambiguous-cmxs"
      with _ -> "unavailable" )

let plugin_build_stamp () = Lazy.force plugin_digest

let warn_non_atomic_rc_concurrent =
  CWarnings.create ~name:"crane-non-atomic-rc-concurrent"
    ~category:CWarnings.CoreCategories.extraction (fun () ->
      Pp.str
        "Set Crane NonAtomicRc is ignored in this unit: it runs on several \
         threads (it starts them, or uses transactional memory), and a \
         non-atomic reference count shared between threads corrupts the \
         heap. Falling back to std::shared_ptr." )

let warn_single_threaded_concurrent =
  CWarnings.create ~name:"crane-single-threaded-concurrent"
    ~category:CWarnings.CoreCategories.extraction (fun () ->
      Pp.str
        "Set Crane SingleThreaded is ignored in this unit: it runs on several \
         threads (it starts them, or uses transactional memory), and one \
         block heap shared between threads corrupts it. Falling back to a \
         heap per thread." )

let check_non_atomic_rc_request config =
  List.iter
    (function
      | Withheld_non_atomic_rc -> warn_non_atomic_rc_concurrent ()
      | Withheld_single_threaded -> warn_single_threaded_concurrent ())
    config.withheld

let extract_callback optstr x =
  if lang () != Cpp then
    CErrors.user_err
      (Pp.str "Extract Callback is supported only for C++ extraction.");

  let qualid_ref = Smartlocate.global_with_alias x in
  match qualid_ref with
  (* Add the alias and qualid_ref to callback extraction.*)
  | GlobRef.ConstRef _ ->
    Lib.add_leaf (callback_extraction (optstr, qualid_ref))
  | _ -> error_constant ?loc:x.CAst.loc qualid_ref

(* A mapping is all Crane knows of the C++ it writes, so the headers a unit
   includes are the [From] headers of the mappings its code uses -- and of
   the mapped types its code computes with, spelled or not.  A type mapping
   without one writes a type nothing promises to declare: it compiles only
   where another mapping in use happens to import its header. *)
let warn_undeclared_mapped_type =
  CWarnings.create ~name:"crane-mapping-without-header" ~category:CWarnings.CoreCategories.extraction
    (fun (r, names) ->
      strbrk "Crane: the mapping of " ++ safe_pr_global r ++ strbrk " writes "
      ++ prlist_with_sep pr_comma str names
      ++ strbrk " but has no From clause, so no header declaring "
      ++ str (if List.length names > 1 then "them" else "it")
      ++ strbrk
           (" is included on its behalf: it compiles only where another mapping in use happens to import one. "
           ^ "Name the header with From \"...\".") )

let check_type_mapping_header r s imports =
  match Cpp_ir.Foreign_template.declared_type_names s with
  | _ :: _ as names when imports = [] -> warn_undeclared_mapped_type (r, List.sort_uniq String.compare names)
  | _ -> ()

(* An operation may lean on the headers of the mapped types its signature
   names: a unit computing with the operation computes with those types, so
   includes their headers too. *)
let signature_imports types =
  let env = Global.env () in
  let rec refs seen c =
    match Constr.kind c with
    | Constr.Const (kn, _) when not (Core.Ref.Can.Set.mem (GlobRef.ConstRef kn) seen) -> (
      let seen = Core.Ref.Can.Set.add (GlobRef.ConstRef kn) seen in
      let cb = Global.lookup_constant kn in
      (* An unmapped type definition stands for the types it unfolds to. *)
      match cb.const_body with
      | Def body when (not (is_custom (GlobRef.ConstRef kn))) && Reduction.is_arity env cb.const_type -> refs seen body
      | _ -> seen )
    | Constr.Ind (ip, _) -> Core.Ref.Can.Set.add (GlobRef.IndRef ip) seen
    | _ -> Constr.fold refs seen c
  in
  Core.Ref.Can.Set.fold (fun r acc -> get_ref_import_list r @ acc) (List.fold_left refs Core.Ref.Can.Set.empty types) []

(* The imports of the customs the unit's files write. *)
let custom_imports customs = StringSet.elements (imports_of ~types:false customs)
let get_custom_imports () = custom_imports (written_customs ())

let warn_borrowed_standard_header =
  CWarnings.create ~name:"crane-mapping-standard-header" ~category:CWarnings.CoreCategories.extraction
    (fun (r, missing) ->
      let headers = List.sort_uniq String.compare (List.map snd missing) in
      strbrk "Crane: the mapping of " ++ safe_pr_global r ++ strbrk " writes "
      ++ prlist_with_sep pr_comma (fun (name, header) -> str name ++ str " (<" ++ str header ++ str ">)") missing
      ++ strbrk " but neither its From clause nor that of a mapped type in its signature names "
      ++ str (if List.length headers > 1 then "those headers" else "that header")
      ++ strbrk ": it compiles only where something else the unit includes happens to declare "
      ++ str (if List.length missing > 1 then "them" else "it")
      ++ strbrk ". Add " ++ prlist_with_sep spc (fun h -> str "\"" ++ str h ++ str "\"") headers
      ++ strbrk " to its From clause.")

let check_operation_mapping_headers r written ~signature imports =
  match written with
  | [] -> ()
  | written ->
    let supplying = imports @ signature_imports signature in
    (* A header outside the standard library may include anything: a
       mapping leaning on one is not judged. *)
    let standard h = not (String.contains h '.' || String.contains h '/') in
    if List.for_all standard supplying then
      match List.filter (fun (_, h) -> not (List.mem h supplying)) written with
      | [] -> ()
      | missing -> warn_borrowed_standard_header (r, missing)

(* Checked once a session, whichever unit writes them first. *)
let operations_checked = ref Core.Ref.Can.Set.empty

(* Unlike a type mapping's, an operation's check needs the mappings of the
   types in its signature, which may be declared after it ([future] after
   the [parE] constructors returning one): it is made where they are all
   known, for the operations a unit writes. *)
let check_written_mapping_headers () =
  let env = Global.env () in
  let constructor_types ((kn, i) : inductive) = Array.to_list (Global.lookup_mind kn).mind_packets.(i).mind_user_lc in
  (* The standard names [r]'s mapping writes: a structured body's, read off
     its term; a text's, off its literal text. *)
  let written r s =
    let of_text s = Cpp_ir.Foreign_template.standard_names_written (Cpp_ir.Foreign_template.term_template s) in
    if not (Mapping_operation.is_operation_head r) then
      match Mapping_operation.statements r with
      | Some b -> Cpp_ir.Foreign_template.standard_names_in (Mapping_term.written_names_of_statements b)
      | None -> of_text s
    else
      match (Mapping_operation.find r).body with
      | Structured t -> Cpp_ir.Foreign_template.standard_names_in (Mapping_term.written_names t)
      | Statements b -> Cpp_ir.Foreign_template.standard_names_in (Mapping_term.written_names_of_statements b)
      | Text s -> of_text s
      | Unsupported _ -> of_text ""
  in
  let check r =
    match r with
    | GlobRef.ConstRef _ -> (
      let typ, _ = Typeops.type_of_global_in_context env (canonical_constant r) in
      match find_custom_opt r with
      | Some s when not (Reduction.is_arity env typ) ->
        check_operation_mapping_headers r (written r s) ~signature:[typ] (get_ref_import_list r)
      | _ -> () )
    | GlobRef.ConstructRef (ip, _) ->
      Option.iter
        (fun s ->
          check_operation_mapping_headers r (written r s) ~signature:(constructor_types ip)
            (get_ref_import_list (GlobRef.IndRef ip)) )
        (find_custom_opt r)
    | GlobRef.IndRef _ | GlobRef.VarRef _ -> ()
  in
  Core.Ref.User.Set.iter
    (fun r ->
      if not (Core.Ref.Can.Set.mem r !operations_checked) then (
        operations_checked := Core.Ref.Can.Set.add r !operations_checked;
        check r ) )
    (written_customs ())

let glob_def_registration : GlobRef.t * Core.Type.extracted -> obj =
  declare_object
  @@ superglobal_object
       "Crane Global Def Type Registration"
       ~cache:(fun (id, ty) -> add_type id ty)
       ~subst:(Some (fun (s, (id, ty)) -> (fst (subst_global s id), ty)))
       ~discharge:(fun x -> Some x)

let register_glob_def id ty =
  check_inside_section ();
  add_type id ty;
  Lib.add_leaf (glob_def_registration (id, ty))

let monads = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneExtrMonad"

let binds = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneExtrMonadBind"

let rets = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneExtrMonadRet"

let add_monad m b r s = monads := Core.Ref.Can.Map.add m (b, r, s) !monads

let add_bind m b r s = binds := Core.Ref.Can.Map.add b (m, r, s) !binds

let add_ret m b r s = rets := Core.Ref.Can.Map.add r (m, b, s) !rets

let is_monad m = Core.Ref.Can.Map.mem m !monads

let is_bind b = Core.Ref.Can.Map.mem b !binds

let is_ret r = Core.Ref.Can.Map.mem r !rets

let get_monad_template_opt m =
  match Core.Ref.Can.Map.find_opt m !monads with
  | Some (_, _, template) -> Some template
  | None -> None

(** Whether a monad's C++ spelling is a reified tree, i.e. names [ITree].

    A reified monad's event family is data, not a type constructor: the tree
    boxes the event and the index it was applied at is erased. *)
let is_monad_reified m =
  match get_monad_template_opt m with
  | None -> false
  | Some t ->
    let n = String.length t and k = String.length "ITree" in
    let rec at i = i + k <= n && (String.sub t i k = "ITree" || at (i + 1)) in
    at 0

(* Whether [ind] is the tree of a monad run where it is written, or the node
   such a tree holds: nothing of either is left to match on. *)
let is_performed_tree ind =
  let holds m =
    match m with
    | GlobRef.IndRef ((mind, i) as ip) when is_monad m && not (is_monad_reified m) ->
      let rec names c =
        match Constr.kind c with
        | Constr.Ind (ip', _) -> Ind.CanOrd.equal ip' ind
        | _ -> Constr.fold (fun found c -> found || names c) false c
      in
      Ind.CanOrd.equal ip ind
      || Array.exists names (Global.lookup_mind mind).Declarations.mind_packets.(i).Declarations.mind_user_lc
    | _ -> false
  in
  Core.Ref.Can.Map.exists (fun m _ -> holds m) !monads

(* A match on a typed-mapped inductive is custom: its template comes from
   the constructor views, and asking compiles it, so that a match on an
   abstract type, or on a constructor without a view, is refused here. *)
let is_custom_match pv =
  match indref_of_match pv with
  | GlobRef.IndRef ip as r when Mapping_plan.is_type_head r ->
    if Mapping_plan.lacks_view ip && is_performed_tree ip then
      CErrors.user_err
        Pp.(
          hov 0
            ( str "Crane: a match on" ++ spc () ++ Printer.pr_global r
            ++ strbrk
                 " inspects a tree of a monad run where it is written, so there is no tree to inspect. Use a mapping \
                  that keeps the tree, as Monad.ITreeReified does." ));
    ignore (Mapping_plan.match_template ip);
    true
  | _ -> false
  | exception Not_found -> false

let monad_of_operation r =
  let of_ operations = Option.map (fun (m, _, _) -> m) (Core.Ref.Can.Map.find_opt r operations) in
  match of_ !binds with Some _ as m -> m | None -> of_ !rets

let is_sequential_bind b =
  match Core.Ref.Can.Map.find_opt b !binds with Some (m, _, _) -> not (is_monad_reified m) | None -> false

let runs_actions () = Core.Ref.Can.Map.exists (fun m _ -> not (is_monad_reified m)) !monads

let monad_extraction : GlobRef.t * GlobRef.t * GlobRef.t * string -> obj =
  declare_object
  @@ superglobal_object
       "Crane Monad extractions"
       ~cache:(fun (m, b, r, str) ->
         add_monad m b r str;
         add_inline_entries true [m];
         add_bind m b r str;
         add_ret m b r str )
       ~subst:
         (Some
            (fun (s, (m, b, r, str)) ->
              ( fst (subst_global s m),
                fst (subst_global s b),
                fst (subst_global s r),
                str ) ) )
       ~discharge:(fun x -> Some x)
(* TODO: figure out what subst is doing/if I need to fix. *)

(** Registers a custom monad extraction with bind and return mappings, plus
    optional import headers. *)
let extract_monad m b r s imports =
  check_inside_section ();
  let mon = Smartlocate.global_with_alias m in
  let bind = Smartlocate.global_with_alias b in
  let ret = Smartlocate.global_with_alias r in
  (* Shared handler for monad extraction (works for both ConstRef and IndRef) *)
  let handle_monad_extraction mon bind ret s imports =
    if is_monad mon then
      CErrors.user_err
        ( str "The term "
        ++ safe_pr_long_global mon
        ++ str " is already defined as a custom monad" );
    List.iter
      (fun i ->
        add_ref_import mon i;
        Lib.add_leaf (ref_imports_object (mon, i)) )
      imports;
    check_type_mapping_header mon s imports;
    Lib.add_leaf (monad_extraction (mon, bind, ret, s));
    Lib.add_leaf (in_customs (mon, Monad_spelling s))
  in
  match mon with
  | GlobRef.ConstRef _ | GlobRef.IndRef _ ->
    handle_monad_extraction mon bind ret s imports
  | _ -> error_constant ?loc:m.CAst.loc mon

let void_ty = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneVoidTy"

let ghost_tm = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneVoidTm"

let add_void_ty v g = void_ty := Core.Ref.Can.Map.add v g !void_ty

let add_ghost_tm v g = ghost_tm := Core.Ref.Can.Map.add g v !ghost_tm

(** The type and the value a suspended action is performed by
    ([Crane.Extraction.suspension]), cached as [unit]'s are. *)
let suspension_cache : (GlobRef.t * GlobRef.t) option ref = ref None

let suspension () =
  match !suspension_cache with
  | Some _ as s -> s
  | None -> (
    match (Rocqlib.lib_ref "crane.suspension.type", Rocqlib.lib_ref "crane.suspension.perform") with
    | s ->
      suspension_cache := Some s;
      Some s
    | exception e when CErrors.noncritical e -> None )

let is_suspension_type r = match suspension () with Some (t, _) -> GlobRef.CanOrd.equal r t | None -> false
let is_perform_constructor r = match suspension () with Some (_, c) -> GlobRef.CanOrd.equal r c | None -> false

let is_void v = Core.Ref.Can.Map.mem v !void_ty || is_suspension_type v

let is_ghost g = Core.Ref.Can.Map.mem g !ghost_tm

(** Caches of the GlobRefs Rocq registers for [unit] and [tt], filled on the
    first lookup that finds them: a lookup is a function of the loaded
    libraries, so they are never emptied. *)
let unit_type_cache : GlobRef.t option ref = ref None
let tt_ctor_cache : GlobRef.t option ref = ref None

let resolve_unit_type () =
  match !unit_type_cache with
  | Some r -> Some r
  | None ->
    (try let r = Rocqlib.lib_ref "core.unit.type" in
         unit_type_cache := Some r; Some r
     with _ -> None)

let resolve_tt_ctor () =
  match !tt_ctor_cache with
  | Some r -> Some r
  | None ->
    (try let r = Rocqlib.lib_ref "core.unit.tt" in
         tt_ctor_cache := Some r; Some r
     with _ -> None)

let is_unit_type r =
  match resolve_unit_type () with
  | Some u -> GlobRef.CanOrd.equal r u
  | None -> false

let is_tt_constructor r =
  match resolve_tt_ctor () with
  | Some u -> GlobRef.CanOrd.equal r u
  | None -> false

(** Checks if a reference has any custom extraction mapping (constant, monad,
    bind, return, void, or ghost). *)
let is_any_custom r =
  is_custom r || is_monad r || is_bind r || is_ret r || is_void r || is_ghost r

(** Checks if a reference has a custom extraction that is inlined. *)
let is_any_inline_custom r =
  (is_custom r && to_inline r)
  || is_monad r
  || is_bind r
  || is_ret r
  || is_void r
  || is_ghost r

let in_void : GlobRef.t * GlobRef.t -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Void extraction"
       ~cache:(fun (v, g) ->
         add_void_ty v g;
         add_inline_entries true [v];
         add_ghost_tm v g;
         add_inline_entries true [g] )
       ~subst:(Some (fun (s, (v, g)) -> (fst (subst_global s v), g)))

let extract_void v g =
  check_inside_section ();
  let void = Smartlocate.global_with_alias v in
  let ghost = Smartlocate.global_with_alias g in
  match void with
  | GlobRef.ConstRef kn ->
    if is_void void then
      CErrors.user_err
        ( str "The term "
        ++ safe_pr_long_global void
        ++ str " is already defined as a void type" );
    Lib.add_leaf (in_void (void, ghost));
    Lib.add_leaf (in_customs (ghost, Void_ghost));
    Lib.add_leaf (inline_extraction (true, [void]))
  | _ -> error_constant ?loc:v.CAst.loc void

let in_skip : GlobRef.t -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Skip extraction"
       ~cache:(fun sk -> add_inline_entries true [sk])
       ~subst:(Some (fun (s, sk) -> fst (subst_global s sk)))

let extract_skip sk =
  check_inside_section ();
  let skip = Smartlocate.global_with_alias sk in
  Lib.add_leaf (in_skip skip);
  Lib.add_leaf (in_customs (skip, Skipped));
  Lib.add_leaf (inline_extraction (true, [skip]))

(* Module skip set - for skipping entire modules during extraction *)
let empty_skip_module_set = ModPath.Set.empty

let skip_module_set =
  Summary.ref empty_skip_module_set ~name:"CraneExtrSkipModule"

let add_skip_module mp = skip_module_set := ModPath.Set.add mp !skip_module_set

let is_skip_module mp = ModPath.Set.mem mp !skip_module_set

let in_skip_module : ModPath.t -> obj =
  declare_object
  @@ superglobal_object_nodischarge
       "Crane Skip Module extraction"
       ~cache:(fun mp -> add_skip_module mp)
       ~subst:(Some (fun (s, mp) -> Mod_subst.subst_mp s mp))

let extract_skip_module m =
  check_inside_section ();
  let mp =
    try Nametab.locate_module m
    with Not_found -> error_unknown_module ?loc:m.CAst.loc m
  in
  Lib.add_leaf (in_skip_module mp)

(* Numeral inductive tracking. Stores (zero_ctor_index, succ_ctor_index) for
   Peano-style numerals, [-1] where the type has no such constructor.
   Constructor indices are 1-based (Rocq convention). *)
type numeral_info = {
  zero_ctor : int; (* constructor index of zero, 1-based *)
  succ_ctor : int; (* constructor index of successor, 1-based *)
  fmt : string; (* format string with %n placeholder for the integer *)
  contextual : bool;
    (* An [int] literal is its bare digits where the type it is converted to
       is stated and is the numeral's ([ContextualIntegerToken]). *)
  converters : GlobRef.t list;
    (* Converter functions (e.g. Nat.of_num_uint), looked up by name in the
       module named after the type, or else in the inductive's own directory
       ({!extract_numeral}).  Used to recognize digit-chain applications and
       fold them into integer literals. *)
  ind : GlobRef.t;
    (* The numeral inductive itself, so a rendering site holding only the
       info can still ask what C++ type the literal has to fit in. *)
  typed : (int * Mapping_descriptor.numeral_action) list option;
    (* A typed mapping's numeral cases; see [table.mli]. *)
}

let numeral_table = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneExtrNumeral"

(* Reverse lookup: converter function → numeral inductive it targets. *)
let converter_table = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneExtrNumeralConv"

let add_numeral_inductive r info =
  numeral_table := Core.Ref.Can.Map.add r info !numeral_table;
  List.iter
    (fun conv -> converter_table := Core.Ref.Can.Map.add conv r !converter_table)
    info.converters

(* The numeral information of a typed mapping's numeral descriptor
   ([type_numerals]): the literal format is its emitter's, with the
   validated decimal digits (and sign) at [%n]. *)
let typed_numeral_info r =
  if not (Mapping_plan.is_type_head r) then None
  else
    match (Mapping_plan.find r).numerals with
    | None -> None
    | Some n ->
      let index p = match List.find_opt (fun (_, a) -> p a) n.cases with Some (j, _) -> j | None -> -1 in
      let fmt, contextual =
        match n.emitter with
        | Mapping_descriptor.Integer_token {prefix; suffix; contextual} -> (prefix ^ "%n" ^ suffix, contextual)
        | Mapping_descriptor.Decimal_constructor callee -> (callee ^ "(\"%n\")", false)
      in
      Some
        { zero_ctor = index (function Mapping_descriptor.Numeral_zero -> true | _ -> false);
          succ_ctor = index (function Mapping_descriptor.Numeral_successor _ -> true | _ -> false);
          fmt;
          contextual;
          converters = n.converters;
          ind = r;
          typed = Some n.cases }

(* The converters of every typed numeral descriptor, by the type they
   build: resolved once per extraction, the first time one is asked for. *)
let typed_converters : GlobRef.t Core.Ref.Can.Map.t option ref = State.cell State.Extraction None

let typed_converter_table () =
  match !typed_converters with
  | Some m -> m
  | None ->
    let m =
      List.fold_left
        (fun m (head, _) ->
          List.fold_left (fun m c -> Core.Ref.Can.Map.add c head m) m (Mapping_plan.numeral_converters head))
        Core.Ref.Can.Map.empty (Mapping_discovery.type_mapping_heads ())
    in
    typed_converters := Some m;
    m

let get_numeral_info r =
  match typed_numeral_info r with Some _ as i -> i | None -> Core.Ref.Can.Map.find_opt r !numeral_table

let is_numeral_inductive r = Option.has_some (get_numeral_info r)

let numeral_ind_of_converter r =
  match Core.Ref.Can.Map.find_opt r (typed_converter_table ()) with
  | Some _ as g -> g
  | None -> Core.Ref.Can.Map.find_opt r !converter_table

let is_numeral_converter r = Option.has_some (numeral_ind_of_converter r)

let in_numeral : GlobRef.t * numeral_info -> obj =
  declare_object
  @@ superglobal_object
       "Crane Numeral extraction"
       ~cache:(fun (r, info) -> add_numeral_inductive r info)
       ~subst:(Some (fun (s, (r, info)) ->
         let r' = fst (subst_global s r) in
         let convs' = List.map (fun c -> fst (subst_global s c))
                        info.converters in
         (r', { info with converters = convs' })))
       ~discharge:(fun x -> Some x)

(** The typed mappings whose head is also [Crane Extract Skip]ped (or is the
    ghost of a [Crane Extract Void]), or given a [Crane Extract Numeral]
    format: an error, raised once mappings are discovered.  A typed type's
    numerals are its descriptor's, and a monad's own [Crane Extract Monad]
    spelling gives way to its type's typed mapping. *)
let check_typed_mapping_conflicts () =
  let refuse ~kind ~fix head instances command =
    CErrors.user_err
      Pp.(
        hov 0
          ( str "Crane: " ++ Printer.pr_global head ++ str " is mapped twice:" ++ spc ()
          ++ str ("by the " ^ kind ^ " mapping") ++ spc ()
          ++ prlist_with_sep (fun () -> str "," ++ spc ()) Printer.pr_global instances
          ++ spc () ++ strbrk ("and by " ^ command ^ ".") ++ spc () ++ strbrk fix ))
  in
  List.iter
    (fun (head, instances) ->
      let refuse = refuse ~kind:"typed" head instances in
      match Core.Ref.Can.Map.find_opt head !customs with
      | Some ((Skipped | Void_ghost) as c) ->
        refuse (custom_command c) ~fix:"Remove one of them: a type mapped by a TypeMapping instance is written."
      | Some (Monad_spelling _) | None ->
        if Core.Ref.Can.Map.mem head !numeral_table then
          refuse "Crane Extract Numeral"
            ~fix:"Remove it: a typed type's literals are given by its TypeMapping's type_numerals.")
    (Mapping_discovery.type_mapping_heads ());
  List.iter
    (fun (head, instances) ->
      Option.iter
        (fun c ->
          refuse ~kind:"operation" head instances (custom_command c)
            ~fix:"Remove one of them: an operation mapped by an OperationMapping instance is written.")
        (Core.Ref.Can.Map.find_opt head !customs))
    (Mapping_discovery.operation_mapping_heads ())

(* A numeral format is documented as a numeric-literal formatting directive, but
   it is rendered by textual [%n] substitution and emitted verbatim as C++
   (the text of a CppIR [Numeral]).  Without a syntax guard a format could smuggle arbitrary C++
   (statements, string/char literals, lambdas, comments, extra placeholders)
   into generated code (CWE-94, source injection).  Restrict it to a numeric
   literal wrapper: exactly one [%n] placeholder and, apart from that, only
   characters that build a numeric literal or a wrapping macro/cast
   ([INT64_C(%n)], [%nu], [static_cast<int64_t>(%n)], [mpz_class(%n)], ...).
   The allowlist excludes the characters needed for statement, string, char,
   comment, or lambda injection (semicolon, braces, quotes, backslash, slash,
   brackets) while leaving every legitimate numeric format valid. *)
let validate_numeral_fmt fmt =
  let len = String.length fmt in
  let rec count_placeholders i acc =
    if i >= len then acc
    else if fmt.[i] = '%' then
      if i + 1 < len && fmt.[i + 1] = 'n' then
        count_placeholders (i + 2) (acc + 1)
      else
        CErrors.user_err
          (Pp.str
             "Crane Extract Numeral: the only placeholder allowed in a format \
              is %n")
    else count_placeholders (i + 1) acc
  in
  if count_placeholders 0 0 <> 1 then
    CErrors.user_err
      (Pp.str
         "Crane Extract Numeral: format must contain exactly one %n placeholder");
  String.iter
    (fun c ->
      let ok =
        (c >= 'A' && c <= 'Z')
        || (c >= 'a' && c <= 'z')
        || (c >= '0' && c <= '9')
        || List.mem c
             [ '%'; '_'; '('; ')'; '<'; '>'; ','; ':'; '+'; '-'; ' ' ]
      in
      if not ok then
        CErrors.user_err
          (Pp.str
             (Printf.sprintf
                "Crane Extract Numeral: format contains disallowed character \
                 %C; only numeric-literal wrappers are permitted"
                c)))
    fmt

(** Detect and register numeral inductive types for optimized extraction.
    Supports both Peano-style inductives (zero/successor pattern, e.g. nat)
    and non-Peano numeric types (e.g. N, Z).  For Peano types, S(S(..O))
    chains are folded.  For all types, digit-chain converters like
    [of_num_uint] are resolved and registered for large-literal folding. *)
let extract_numeral r fmt =
  check_inside_section ();
  validate_numeral_fmt fmt;
  let g = Smartlocate.global_with_alias r in
  Dumpglob.add_glob ?loc:r.CAst.loc g;
  match g with
  | GlobRef.IndRef (kn, i) ->
    let mib = Global.lookup_mind kn in
    let mip = mib.mind_packets.(i) in
    (* Try to detect a Peano pattern: the last nullary constructor is taken
       as zero and the last unary one as successor, -1 where there is none.
       Non-Peano types get indices too (N: N0 and Npos; Z: Z0 and Zneg), and
       are not folded only because [Core_passes.Numeral_literal.peano] never finds a
       chain of them ending in the zero constructor. *)
    let ctor_arities = mip.mind_consnrealdecls in
    let zero_idx = ref (-1) in
    let succ_idx = ref (-1) in
    Array.iteri
      (fun j arity ->
        if arity = 0 then
          zero_idx := j + 1 (* 1-based *)
        else if arity = 1 then
          succ_idx := j + 1 )
      ctor_arities;
    (* Resolve converter functions (e.g. Nat.of_num_uint, Z.of_num_int).
       These live in a module named after the type (e.g. module Nat for nat),
       which may differ from the module where the inductive is defined
       (e.g. nat is in Corelib.Init.Datatypes, not Corelib.Init.Nat). *)
    let ind_path = Nametab.path_of_global g in
    let ind_label = Libnames.basename ind_path in
    let module_name =
      String.capitalize_ascii (Names.Id.to_string ind_label) in
    let converter_names = ["of_num_uint"; "of_num_int"] in
    (* Only a converter that returns the type itself computes a literal of
       it: [Nat.of_num_int] returns an [option nat], which no folded literal
       is. *)
    let returns_the_type c =
      let rec conclusion t =
        match Constr.kind t with
        | Constr.Prod (_, _, b) | Constr.LetIn (_, _, _, b) -> conclusion b
        | _ -> t
      in
      let ty, _ = Typeops.type_of_global_in_context (Global.env ()) c in
      match Constr.kind (conclusion ty) with
      | Constr.Ind (ind, _) -> GlobRef.CanOrd.equal (GlobRef.IndRef ind) g
      | _ -> false
    in
    let converters =
      List.filter returns_the_type @@
      List.filter_map (fun name ->
        (* Try <Module>.of_num_uint (e.g. Nat.of_num_uint) *)
        let qstr = module_name ^ "." ^ name in
        try Some (Nametab.locate (Libnames.qualid_of_string qstr))
        with Not_found ->
          (* Fallback: try in the inductive's own directory *)
          let ind_dir = Libnames.(pop_dirpath (dirpath_of_path ind_path)) in
          let qid = Libnames.make_qualid ind_dir (Names.Id.of_string name) in
          try Some (Nametab.locate qid) with Not_found -> None)
        converter_names
    in
    let info =
      { zero_ctor = !zero_idx; succ_ctor = !succ_idx;
        fmt = fmt; contextual = false; converters = converters; ind = g; typed = None }
    in
    Lib.add_leaf (in_numeral (g, info))
  | _ ->
    CErrors.user_err
      (Pp.str "Crane Extract Numeral: argument must be an inductive type")

(* Try to skip as either a module or a global reference *)
let extract_skip_or_module q =
  check_inside_section ();
  (* First try to resolve as a module *)
  let mpo =
    match Nametab.locate_module q with
    | mp -> Some mp
    | exception Not_found -> None
  in
  match mpo with
  | Some mp ->
    (* It's a module - skip it *)
    Lib.add_leaf (in_skip_module mp)
  | None ->
    (* Not a module, try as a global reference *)
    let skip = Smartlocate.global_with_alias q in
    Lib.add_leaf (in_skip skip);
    Lib.add_leaf (in_customs (skip, Skipped));
    Lib.add_leaf (inline_extraction (true, [skip]))

(** {2 Tables synchronization} *)

let reset_tables () = State.reset State.Extraction

(** {2 Local fixpoint groups recursing at a ground instance} *)

let erased_fix_groups = State.cell State.Extraction ([] : Core.Occurrence.t list)

let add_erased_fix_group occ = erased_fix_groups := occ :: !erased_fix_groups

let is_erased_fix_group occ = List.exists (Core.Occurrence.equal occ) !erased_fix_groups

(** {2 Baked constants ([Crane Bake c])} *)

(* A file the bake driver's compilation read: a runtime header, named
   relative to the directory holding Crane's runtime ([cpp/shared_array.h]),
   or any other file by its absolute path; and its digest then. *)
type bake_input = {file : string; in_runtime : bool; digest : Digest.t}

(* What a baked constant is initialised with: the name its image is declared
   under, and the image itself, C++ text ({!Driver.Bake}); and what the image
   was computed from outside the Rocq document, which an extraction checks
   is unchanged ({!Driver.Bake_inputs}): the files the driver's compilation
   read, the compiler ([clang++ --version]) and [CRANE_BAKE_FLAGS]. *)
type baked = {symbol : string; image : string; inputs : bake_input list; compiler : string; env_flags : string}

let bake_table = Summary.ref Core.Ref.Can.Map.empty ~name:"CraneExtrBake"

let add_baked (r, b) =
  bake_table := Core.Ref.Can.Map.add r b !bake_table;
  (* A baked constant is never inlined: its uses read the value its
     declaration is initialised with. *)
  add_inline_entries false [r]

let bake_object : GlobRef.t * baked -> obj =
  declare_object
  @@ superglobal_object
       "Crane Bake"
       ~cache:add_baked
       ~subst:(Some (fun (s, (r, b)) -> (fst (subst_global s r), b)))
       ~discharge:(fun x -> Some x)

let record_baked r b = Lib.add_leaf (bake_object (r, b))

let baked_image r = Core.Ref.Can.Map.find_opt r !bake_table

(* The constant the extraction driving a bake is for: its initialiser is
   handed to [crane::bake::root], and every unit initialises it. *)
let bake_root : GlobRef.t option ref = ref None

let is_bake_root r = match !bake_root with Some c -> Core.Ref.Can.equal c r | None -> false

let {Goptions.get = bake_flags} =
  declare_string_option_and_ref ~key:["Crane"; "Bake"; "Flags"] ~value:"" ()

(* Separate extraction has one file per image. Keep the cache symbol as
   the identity of the serialized image and qualify its emitted descriptor. *)
let separate_bake_images = ref false

let baked_descriptor ~reserved = function
  | GlobRef.ConstRef c ->
    (* Escape the entire component when needed. Reserve the escape prefix
       too, so two Rocq names cannot turn into the same C++ identifier. *)
    let escaped name =
      let letter = function 'a' .. 'z' | 'A' .. 'Z' -> true | _ -> false in
      let identifier_char = function '0' .. '9' | '_' -> true | ch -> letter ch in
      let rec double_underscore i =
        i + 1 < String.length name
        && ((name.[i] = '_' && name.[i + 1] = '_') || double_underscore (i + 1))
      in
      if name <> "" && letter name.[0] && String.for_all identifier_char name
         && not (double_underscore 0 || String.starts_with ~prefix:"encoded_" name
                 || String.starts_with ~prefix:"baked_" name || reserved name)
         && name.[String.length name - 1] <> '_' then name
      else
        "encoded_" ^ String.concat "" (List.init (String.length name) (fun i -> Printf.sprintf "%02x" (Char.code name.[i])))
    in
    let path = String.split_on_char '.' (KerName.to_string (Constant.canonical c)) in
    (match List.rev path with
     | label :: modules ->
       (String.concat "::" ("baked_data" :: List.rev_map escaped modules), "baked_" ^ escaped label)
     | [] -> assert false)
  | _ -> assert false

let baked_cpp_name ~reserved r (b : baked) =
  if !separate_bake_images then
    let scope, name = baked_descriptor ~reserved r in
    "::" ^ scope ^ "::" ^ name
  else b.symbol

let baked_constants () = Core.Ref.Can.Map.bindings !bake_table
