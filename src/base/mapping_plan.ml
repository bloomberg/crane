(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** See [mapping_plan.mli]. *)

open Names
open Mapping_descriptor

type type_expr =
  | Name of string
  | Int of Cpp_ir.Integer_type.t
  | Apply of string * argument list
  | Parameter of int
  | Pointer of type_expr
  | Const of type_expr
  | Verbatim of string
  | Boxed of int * type_expr

and argument = Type of type_expr | Value of string

type build = Template of string | Statements of Cpp.stmt list

type view = {
  requirement : observation_requirement;
  test : string;
  fields : (int * projection) list;
  field_types : (int * string) list;
  field_heads : (int * GlobRef.t) list;
}

type constructor = { source : Names.constructor; build : build; view : view option }

type interface = Abstract | Algebraic of constructor list

type view_kind = Read_view | Write_view

type escape = Materialise of string | Borrow_only

type view_plan = {
  view_type : type_expr;
  from_canonical : string;
  escape : escape;
  view_headers : string list;
}

type views = {
  read : view_plan option;
  write : view_plan option;
  read_from_write : string option;
}

type numerals = {
  cases : (int * numeral_action) list;
  emitter : numeral_emitter;
  converters : GlobRef.t list;
}

type local = {
  local_type : type_expr;
  local_view : string;
  constructions : initialisers;
}

and initialisers = (GlobRef.t * Mapping_descriptor.Cpp.term) list

type t = {
  instance : GlobRef.t;
  head : GlobRef.t;
  canonical : type_expr;
  transparent : int option;
  type_arity : int;
  components : (string * int) list;
  component_binders : (string * int) list;
  copy : copy_model;
  access : access_model;
  value_model : value_model;
  lifetime : lifetime_model;
  release : release_plan;
  interface : interface;
  views : views;
  specialisations : specialisation list;
  type_headers : string list;
  headers : string list;
  numerals : numerals option;
  local : local option;  (** where the head declares [LocalStorage] *)
  constructions : initialisers;
  machine_integer : string option;
}

and specialisation = { conditions : (int * type_expr) list; plan : t }

let is_type_head g = Mapping_discovery.has_type_mapping g

let mapped_prim_string () =
  let name = "strings.pstring.type" in
  if Rocqlib.has_ref name then
    let g = Rocqlib.lib_ref name in
    if is_type_head g then Some g else None
  else None

let inductive_of = function
  | GlobRef.ConstructRef (ip, _) -> Some (GlobRef.IndRef ip)
  | _ -> None

let is_mapped g =
  is_type_head g || match inductive_of g with Some i -> is_type_head i | None -> false

(** {1 Diagnostics} *)

let fail_head head detail =
  CErrors.user_err
    Pp.(hov 0 (str "Crane: the typed mapping of" ++ spc () ++ Printer.pr_global head ++ str ":" ++ spc () ++ detail))

let fail_plan p detail =
  CErrors.user_err
    Pp.(
      hov 0
        ( str "Crane: the typed mapping" ++ spc () ++ Printer.pr_global p.instance ++ spc () ++ str "of"
        ++ spc () ++ Printer.pr_global p.head ++ str ":" ++ spc () ++ detail ))

(** {1 Compilation} *)

let parameter_id k = Id.of_string (Printf.sprintf "crane_mapped_parameter_%d" k)

(* The head applied to one fresh variable per binder of its arity, in an
   environment declaring them. *)
let rec generic_query env sigma g =
  let sigma, head = Evd.fresh_global env sigma g in
  let rec go env k ids ty =
    match EConstr.kind sigma (Reductionops.whd_all env sigma ty) with
    | Constr.Prod (na, dom, codom) ->
      let id = parameter_id k in
      let decl = Context.Named.Declaration.LocalAssum (Context.make_annot id na.Context.binder_relevance, dom) in
      go (EConstr.push_named Environ.ProofVar decl env) (k + 1) ((id, is_arity env sigma dom) :: ids)
        (EConstr.Vars.subst1 (EConstr.mkVar id) codom)
    | _ -> (env, List.rev ids)
  in
  let env, binders = go env 0 [] (Retyping.get_type_of env sigma head) in
  let ids = List.map fst binders in
  (env, sigma, EConstr.mkApp (head, Array.of_list (List.map EConstr.mkVar ids)), ids, List.map snd binders)

(* Whether a binder of type [t] is a type (or type family) parameter: a
   use's C++ type arguments are those of its type parameters only, an
   instance or a value parameter taking no position among them. *)
and is_arity env sigma t =
  let rec go env t =
    match EConstr.kind sigma (Reductionops.whd_all env sigma t) with
    | Constr.Prod (x, a, c) -> go (EConstr.push_rel (Context.Rel.Declaration.LocalAssum (x, a)) env) c
    | Constr.Sort _ -> true
    | _ -> false
  in
  go env t

let index_of id ids =
  let rec go k = function [] -> None | x :: r -> if Id.equal x id then Some k else go (k + 1) r in
  go 0 ids

(* The parameter a closed Rocq type names, if it is one. *)
let parameter_of_type ids c = match Constr.kind c with Constr.Var id -> index_of id ids | _ -> None

(* The parameter field [n] of the constructor [d] is declared at, if it is
   declared at one. *)
let parameter_of_field env (d : declaration) n =
  match d.reference with
  | GlobRef.ConstructRef (((mind, _), _) as k) -> (
    let mib = Environ.lookup_mind mind env in
    let nparams = mib.Declarations.mind_nparams in
    let ty, _ = Typeops.type_of_global_in_context env (GlobRef.ConstructRef k) in
    let decls = List.rev (fst (Term.decompose_prod_decls ty)) in
    let p = nparams + n in
    match List.nth_opt decls p with
    | Some decl -> (
      match Constr.kind (Context.Rel.Declaration.get_type decl) with
      | Constr.Rel j when p - j >= 0 && p - j < nparams -> Some (p - j)
      | _ -> None )
    | None -> None )
  | _ -> None

(* The inductive the type of field [n] of the constructor [d] is, when it is
   another inductive applied to no argument. *)
let other_inductive_field env (d : declaration) n =
  match d.reference with
  | GlobRef.ConstructRef (((mind, _) as ind, _) as k) -> (
    let mib = Environ.lookup_mind mind env in
    let ty, _ = Typeops.type_of_global_in_context env (GlobRef.ConstructRef k) in
    let decls = List.rev (fst (Term.decompose_prod_decls ty)) in
    match List.nth_opt decls (mib.Declarations.mind_nparams + n) with
    | Some decl -> (
      match Constr.kind (Context.Rel.Declaration.get_type decl) with
      | Constr.Ind (ind', _) when not (Ind.CanOrd.equal ind ind') -> Some (GlobRef.IndRef ind')
      | _ -> None )
    | None -> None )
  | _ -> None

(* Whether field [n] of the constructor [d] is a recursive occurrence of its
   inductive, applied to the inductive's parameters in order. *)
let recursive_field env (d : declaration) n =
  match d.reference with
  | GlobRef.ConstructRef (((mind, _) as ind, _) as k) -> (
    let mib = Environ.lookup_mind mind env in
    let nparams = mib.Declarations.mind_nparams in
    let ty, _ = Typeops.type_of_global_in_context env (GlobRef.ConstructRef k) in
    let decls = List.rev (fst (Term.decompose_prod_decls ty)) in
    let p = nparams + n in
    match List.nth_opt decls p with
    | Some decl -> (
      let head, args = Constr.decompose_app_list (Context.Rel.Declaration.get_type decl) in
      match Constr.kind head with
      | Constr.Ind (ind', _) when Ind.CanOrd.equal ind ind' && List.length args = nparams ->
        List.for_all Fun.id
          (List.mapi (fun i a -> match Constr.kind a with Constr.Rel j -> p - j = i | _ -> false) args)
      | _ -> false )
    | None -> false )
  | _ -> false

let starts_at text i s =
  let k = String.length s in
  i + k <= String.length text && String.sub text i k = s

(* [%stored(x)] spelled as the [%tN] of the parameter [x] is, and each hole
   [%h] of [renamed] as the text [renamed] gives it. *)
let compile_template ?(renamed = []) ?(boxed = fun _ -> false) ~fail ~stored text =
  let n = String.length text in
  let b = Buffer.create n in
  let rec go i =
    if i >= n then ()
    else if starts_at text i "%stored(" then (
      let close = try String.index_from text i ')' with Not_found -> n in
      let start = i + String.length "%stored(" in
      let name = String.trim (String.sub text start (max 0 (close - start))) in
      Buffer.add_string b (Printf.sprintf (if boxed name then "%%elem%d" else "%%t%d") (stored name));
      go (close + 1) )
    else
      match List.find_opt (fun (h, _) -> starts_at text i h) renamed with
      | Some (h, r) ->
        Buffer.add_string b r;
        go (i + String.length h)
      | None ->
    if starts_at text i "%tmp" && i + 4 < n && text.[i + 4] >= '0' && text.[i + 4] <= '9' then
      fail
        (Pp.strbrk
           "a template uses a fresh-name hole (%tmpN), which constructor and \
            match templates do not support yet; bind the value with a \
            constructor view instead.")
    else (
      Buffer.add_char b text.[i];
      go (i + 1) )
  in
  go 0;
  Buffer.contents b

(* A type of the plan in the legacy type-template vocabulary. *)
let rec text_of_type_expr = function
  | Name s | Verbatim s -> s
  | Int t -> Cpp_ir.Integer_type.spelling t
  | Apply (s, args) ->
    s ^ "<" ^ String.concat ", " (List.map (function Type t -> text_of_type_expr t | Value v -> v) args) ^ ">"
  | Parameter i -> Printf.sprintf "%%t%d" i
  | Boxed (i, _) -> Printf.sprintf "%%elem%d" i
  | Pointer t -> text_of_type_expr t ^ "*"
  | Const t -> "const " ^ text_of_type_expr t

let compile ?(fixed = []) env sigma (r : Mapping_discovery.resolved_type_mapping) head ids kinds =
  let m = r.type_mapping in
  (* A binder a specialisation fixes ([fixed], binder and term) stands for
     the term it is fixed to. *)
  let parameter_of_type ids c =
    match parameter_of_type ids c with
    | Some i -> Some i
    | None -> List.find_map (fun (k, t) -> if Constr.equal t c then Some k else None) fixed
  in
  (* The position of binder [i] among the type arguments of a use. *)
  let position i = List.length (List.filter Fun.id (List.filteri (fun j _ -> j < i) kinds)) in
  let fail detail = fail_head head Pp.(str "the instance" ++ spc () ++ Printer.pr_global r.type_instance ++ spc () ++ detail) in
  let unsupported what c =
    fail
      Pp.(
        strbrk what ++ spc () ++ Printer.pr_constr_env env (Evd.from_env env) c ++ str ","
        ++ spc ()
        ++ strbrk
             "which is not one of the parameters of the mapped type; a \
              component's type must be a parameter, so that its stored C++ \
              type is the one Crane chooses for that type argument.")
  in
  let components =
    List.map
      (fun c ->
        let i =
          match c.component_type with
          | Known_type t -> (
            match parameter_of_type ids t with
            | Some i -> i
            | None -> unsupported ("gives component \"" ^ c.component_name ^ "\" the type") t )
          | Field_type (d, n) -> (
            match parameter_of_field env d n with
            | Some i -> i
            | None ->
              fail
                (Pp.strbrk
                   (Printf.sprintf
                      "gives component \"%s\" the type of field %d of a constructor, which is not one \
                       of the parameters of the mapped type."
                      c.component_name n)) )
        in
        (c.component_name, i))
      m.type_components
  in
  let stored x =
    match List.assoc_opt x components with
    | Some i -> position i
    | None -> fail (Pp.strbrk (Printf.sprintf "names the undeclared component \"%s\"." x))
  in
  let rec type_expr = function
    | Cpp.Name s -> Name s
    | Cpp.Apply (s, args) ->
      Apply (s, List.map (function Cpp.Type_arg t -> Type (type_expr t) | Cpp.Value_arg v -> Value v) args)
    | Cpp.Source_type t -> (
      match parameter_of_type ids t with
      | Some i -> Parameter (position i)
      | None -> unsupported "names the source type" t )
    | Cpp.Stored_component x -> Parameter (stored x)
    | Cpp.Pointer t -> Pointer (type_expr t)
    | Cpp.Const t -> Const (type_expr t)
    | Cpp.Unsafe_verbatim s -> Verbatim s
    | Cpp.Int t -> Int t
    | Cpp.Bool -> Name "bool"
    | Cpp.Float64 -> Name "double"
    | Cpp.Result_type -> fail (Pp.strbrk "names ResultType, which only an operation's body can name.")
    | Cpp.Boxed_component (x, w) -> Boxed (stored x, type_expr w)
    | Cpp.Type_parameter _ -> fail (Pp.strbrk "names a TypeParameter, which only an operation's body can name; use SourceType.")
  in
  let template = compile_template ~fail ~stored in
  (* A component the canonical type boxes is boxed wherever a constructor
     names it, as the canonical type is. *)
  let rec boxed_names = function
    | Cpp.Boxed_component (x, _) -> [x]
    | Cpp.Apply (_, args) -> List.concat_map (function Cpp.Type_arg t -> boxed_names t | Cpp.Value_arg _ -> []) args
    | Cpp.Pointer t | Cpp.Const t -> boxed_names t
    | _ -> []
  in
  let boxed_components = boxed_names m.type_cpp in
  let build_template = compile_template ~boxed:(fun x -> List.mem x boxed_components) ~fail ~stored in
  (* A view's conversions are term templates of one value argument: the
     canonical value ([%value]) or the view ([%view]) is its [%a0]. *)
  let construction ~hole = function
    | Expr e -> compile_template ~renamed:[(hole, "%a0")] ~fail ~stored e
    | With_body _ ->
      fail (Pp.strbrk "materialises a view with a WithBody construction, which is not supported yet; use Expr.")
    | Structured _ | Statements _ ->
      fail (Pp.strbrk "materialises a view with a structured construction, which only an operation's body can be; use Expr.")
    | Unsupported _ -> fail (Pp.strbrk "materialises a view with an Unsupported construction, which only an operation can be.")
  in
  (* A view conversion may read its component types back from a value
     ({!Cpp_passes.View_args}), with [obj.h]. *)
  let names_component text =
    let n = String.length text in
    let rec at i = i + 2 < n && ((text.[i] = '%' && text.[i + 1] = 't') || at (i + 1)) in
    at 0
  in
  let view_plan (v : view_spec) =
    let from_canonical = construction ~hole:"%value" (Expr v.view_from_canonical) in
    { view_type = type_expr v.view_cpp;
      from_canonical;
      escape =
        ( match v.view_escape with
        | Materialise_view k -> Materialise (construction ~hole:"%view" k)
        | Borrow_only -> Borrow_only );
      view_headers = (v.view_headers @ if names_component from_canonical then ["obj.h"] else []) }
  in
  let views =
    match m.type_views with
    | No_views -> {read = None; write = None; read_from_write = None}
    | Read_views r -> {read = Some (view_plan r); write = None; read_from_write = None}
    | Read_write_views (r, w, conv) ->
      { read = Some (view_plan r);
        write = Some (view_plan w);
        read_from_write = Some (construction ~hole:"%view" (Expr conv)) }
  in
  let interface =
    match m.type_interface with
    | Abstract_interface -> Abstract
    | Algebraic_interface ctors ->
      Algebraic
        (List.map
           (fun c ->
             let source =
               match c.ctor_source.reference with
               | GlobRef.ConstructRef k -> k
               | _ -> CErrors.anomaly Pp.(str "Crane: a validated constructor mapping names no constructor.")
             in
             let build : build =
               match c.ctor_build with
               | Expr e -> Template (build_template e)
               | With_body ("", b) -> Template (build_template b)
               | With_body (i, b) -> Template ("%result = " ^ build_template i ^ "; " ^ build_template b)
               | Statements b -> Statements b
               | Structured _ ->
                 fail (Pp.strbrk "builds a constructor with a Structured construction, which only an operation's body can be; use Expr.")
               | Unsupported _ -> fail (Pp.strbrk "builds a constructor with an Unsupported construction, which only an operation can be.")
             in
             (* A field declared at a type parameter is spelled as that
                parameter's [%tN]; a recursive field as the matched value's
                type, [%ty], which is the canonical type at the instantiation
                the value is read at (an erased one where it is boxed). *)
             let field_type n =
               match parameter_of_field env c.ctor_source n with
               | Some i -> Some (Printf.sprintf "%%t%d" (position i))
               | None -> if recursive_field env c.ctor_source n then Some "%ty" else None
             in
             let view =
               Option.map
                 (fun v ->
                   { requirement = v.view_requirement;
                     test = template v.case_test;
                     fields =
                       List.map
                         (fun (n, p) ->
                           (* [%ret], the projection's result: the field's
                              type, where the plan spells it, else the type
                              the match gives the field's binder (an
                              existential's). *)
                           let template e =
                             let renamed =
                               match field_type n with
                               | Some t -> [("%ret", t)]
                               | None -> [("%ret", Printf.sprintf "%%b%dt%d" (snd source - 1) n)]
                             in
                             compile_template ~renamed ~fail ~stored e
                           in
                           ( n,
                             match p with
                             | Owned_projection e -> Owned_projection (template e)
                             | Canonical_borrow_projection e -> Canonical_borrow_projection (template e)
                             | Read_view_projection e -> Read_view_projection (template e) ))
                         v.case_fields;
                     field_types =
                       List.filter_map (fun (n, _) -> Option.map (fun t -> (n, t)) (field_type n)) v.case_fields;
                     field_heads =
                       List.filter_map
                         (fun (n, _) -> Option.map (fun g -> (n, g)) (other_inductive_field env c.ctor_source n))
                         v.case_fields })
                 c.ctor_view
             in
             {source; build; view})
           ctors)
  in
  let numerals =
    Option.map
      (fun (s : numeral_spec) ->
        { cases =
            List.filter_map
              (fun c ->
                match c.numeral_constructor.reference with
                | GlobRef.ConstructRef (_, j) -> Some (j, c.numeral_action)
                | _ -> None)
              s.numeral_cases;
          emitter = s.numeral_emitter;
          converters = List.map (fun (d : declaration) -> d.reference) s.numeral_converters })
      m.type_numerals
  in
  let initialisers = List.map (fun c -> (c.initialised_by.reference, c.initialiser)) in
  let source = EConstr.of_constr r.type_source in
  let local =
    Option.map
      (fun (l : local_storage) ->
        { local_type = type_expr l.local_cpp;
          local_view = l.local_view;
          constructions = initialisers l.local_constructions })
      (Mapping_discovery.resolve_local_storage env sigma source)
  in
  let constructions =
    match Mapping_discovery.resolve_canonical_constructions env sigma source with
    | Some c -> initialisers c.canonical_constructions
    | None -> []
  in
  { instance = r.type_instance;
    numerals;
    local;
    constructions;
    machine_integer =
      Option.map
        (fun (m : Mapping_descriptor.machine_integer) -> construction ~hole:"%value" (Expr m.machine_integer))
        (Mapping_discovery.resolve_machine_integer env sigma source);
    head;
    canonical = type_expr m.type_cpp;
    type_arity = List.length (List.filter Fun.id kinds);
    transparent = (match m.type_cpp with Cpp.Source_type t -> parameter_of_type ids t | _ -> None);
    components = List.map (fun (x, i) -> (x, position i)) components;
    component_binders = components;
    copy = m.type_copy;
    access = m.type_access;
    value_model = m.type_model;
    lifetime = m.type_lifetime;
    release = m.type_release;
    interface;
    views;
    specialisations = [];
    type_headers = m.type_headers;
    headers = m.type_headers @ List.concat_map (fun v -> v.view_headers) (List.filter_map Fun.id [views.read; views.write]) }

let plans : t Core.Ref.Can.Map.t ref = State.cell State.Extraction Core.Ref.Can.Map.empty

let compiled () = Core.Ref.Can.Map.fold (fun _ p acc -> p :: acc) !plans []

let duplicates_name s =
  Core.Ref.Can.Map.exists
    (fun _ p ->
      (match p.canonical with
      | Name n | Apply (n, _) | Verbatim n -> String.equal n s
      | Int t -> String.equal (Cpp_ir.Integer_type.spelling t) s
      | Parameter _ | Pointer _ | Const _ | Boxed _ -> false)
      && match p.copy with Bit_copy | Copy_components _ -> false | Retain_identity | Duplicate_value | Unknown_copy -> true)
    !plans

let numeral_converters head =
  try
    let env = Global.env () in
    let sigma = Evd.from_env env in
    let env, sigma, query, _, _ = generic_query env sigma head in
    match Mapping_discovery.resolve_type_mapping env sigma query with
    | Some {type_mapping = {type_numerals = Some s; _}; _} -> List.map (fun (d : declaration) -> d.reference) s.numeral_converters
    | _ -> []
  with e when CErrors.noncritical e -> []

let rec find g =
  let head = match inductive_of g with Some i -> i | None -> g in
  match Core.Ref.Can.Map.find_opt head !plans with
  | Some p -> p
  | None ->
    let env = Global.env () in
    let sigma = Evd.from_env env in
    let env, sigma, query, ids, kinds = generic_query env sigma head in
    let p =
      match Mapping_discovery.resolve_type_mapping env sigma query with
      | Some r ->
        let p = compile env sigma r head ids kinds in
        let specialisations = specialisations_of head p kinds in
        { p with
          specialisations;
          headers = p.headers @ List.concat_map (fun s -> s.plan.headers) specialisations }
      | None ->
        fail_head head
          (Pp.strbrk
             "no TypeMapping instance applies to every instantiation of its \
              parameters; an instance for particular arguments is used only \
              beside a generic one.")
    in
    plans := Core.Ref.Can.Map.add head p !plans;
    p

(* The specialisations of the mapped head [head], whose generic plan is
   [generic] and whose binders are type parameters where [kinds] says: each
   other [TypeMapping] instance whose pattern fixes some of the type
   arguments to closed mapped types and leaves the other binders holes,
   compiled as a plan of its own, with the C++ type each fixed argument is
   at its position.  It must agree with [generic] on everything but its
   C++ spellings: the components, how values are copied, accessed and
   released, and which views there are. *)
and specialisations_of head (generic : t) kinds =
  let env0 = Global.env () in
  let instances =
    Option.default [] (List.find_map (fun (h, l) -> if GlobRef.CanOrd.equal h head then Some l else None) (Mapping_discovery.type_mapping_heads ()))
  in
  let position k = List.length (List.filter Fun.id (List.filteri (fun j _ -> j < k) kinds)) in
  let cls = Option.get (Mapping_decode.registered "TypeMapping") in
  let fail_inst gr detail = fail_head head Pp.(str "the instance" ++ spc () ++ Printer.pr_global gr ++ spc () ++ detail) in
  List.filter_map
    (fun gr ->
      if GlobRef.CanOrd.equal gr generic.instance then None
      else
        let env, sigma, _, concl = Mapping_discovery.instantiate_rigid env0 (Evd.from_env env0) gr in
        let arg =
          match EConstr.decompose_app_list sigma concl with
          | h, [a] when (match EConstr.kind sigma h with Constr.Ind (i, _) -> Option.equal GlobRef.CanOrd.equal (Some (GlobRef.IndRef i)) (Some cls) | _ -> false) -> a
          | _ -> CErrors.anomaly Pp.(str "Crane: a TypeMapping instance without a class argument.")
        in
        let args = List.map (EConstr.to_constr sigma) (snd (EConstr.decompose_app_list sigma arg)) in
        if List.length args <> List.length kinds then None
        else
          let fixed = List.filter_map (fun (k, a) -> match Constr.kind a with Constr.Var _ -> None | _ -> Some (k, a)) (List.mapi (fun k a -> (k, a)) args) in
          if fixed = [] then None
          else
            let ids = List.mapi (fun k a -> match Constr.kind a with Constr.Var id -> id | _ -> parameter_id (1000 + k)) args in
            match Mapping_discovery.resolve_type_mapping env sigma arg with
            | Some r when GlobRef.CanOrd.equal r.type_instance gr ->
              let closed_cpp (k, a) =
                if not (List.nth kinds k) then
                  fail_inst gr (Pp.strbrk "fixes a binder that is not a type parameter of the mapped type.");
                match closed_mapped_type a with
                | Some e -> (position k, e)
                | None -> fail_inst gr (Pp.strbrk "fixes a type argument to a type that is not a mapped type without parameters.")
              in
              let conditions = List.map closed_cpp fixed in
              let plan = compile ~fixed env sigma r head ids kinds in
              let kinds_of (v : views) = (Option.has_some v.read, Option.has_some v.write) in
              if
                plan.components <> generic.components
                || plan.copy <> generic.copy || plan.access <> generic.access
                || plan.value_model <> generic.value_model || plan.release <> generic.release
                || kinds_of plan.views <> kinds_of generic.views
              then
                fail_inst gr
                  (Pp.strbrk
                     "maps particular arguments of the type differently from its generic instance in more than \
                      its C++ spellings: its components, copy, access, value and release models and the kinds \
                      of view it declares must be the generic instance's.");
              Some {conditions; plan}
            | _ -> None)
    instances

(* The canonical type of [a], a mapped head applied to nothing, where that
   names no type argument. *)
and closed_mapped_type a =
  let h, args = Constr.decompose_app_list a in
  let mapped = match Constr.kind h with
    | Constr.Ind (i, _) -> Some (GlobRef.IndRef i)
    | Constr.Const (c, _) -> Some (GlobRef.ConstRef c)
    | _ -> None
  in
  match mapped with
  | Some g when args = [] && is_type_head g && closed (find g).canonical -> Some (find g).canonical
  | _ -> None

(* Whether [e] names no type argument. *)
and closed = function
  | Parameter _ | Boxed _ -> false
  | Name _ | Int _ | Verbatim _ -> true
  | Pointer t | Const t -> closed t
  | Apply (_, args) -> List.for_all (function Type t -> closed t | Value _ -> true) args

(** {1 Queries} *)

let instantiate (type p) ?(boxed = fun _ -> false) (e : type_expr) (tys : p Cpp_ir.Type.t list) : p Cpp_ir.Type.t =
  let rec go : type_expr -> p Cpp_ir.Type.t = function
    | Boxed (i, w) -> if boxed i then go w else go (Parameter i)
    | Name s -> External (s, [])
    | Int t -> External (Cpp_ir.Integer_type.spelling t, [])
    | Apply (s, args) -> External (s, List.map (function Type t -> go t | Value v -> Cpp_ir.Type.External (v, [])) args)
    | Parameter i -> ( match List.nth_opt tys i with Some t -> t | None -> Any )
    | Pointer t -> Pointer (go t)
    | Const t -> Const (go t)
    | Verbatim s -> External (s, [])
  in
  go e



let boxing plan =
  let rec find = function
    | Boxed (i, w) -> Some (i, w)
    | Apply (_, args) -> List.find_map (function Type t -> find t | Value _ -> None) args
    | Pointer t | Const t -> find t
    | Name _ | Int _ | Parameter _ | Verbatim _ -> None
  in
  find plan.canonical

let integer plan = match plan.canonical with Int t -> Some t | _ -> None

let successor ((ind, j) : Names.constructor) =
  let r = GlobRef.IndRef ind in
  if not (is_type_head r) then None
  else
    let p = find r in
    match (integer p, p.numerals) with
    | Some t, Some {cases; _} when List.assoc_opt j cases = Some (Numeral_successor 0) -> Some t
    | _ -> None

let wrapper_text plan =
  Option.map
    (fun (i, w) ->
      let rec element = function
        | Parameter j when j = i -> Parameter 0
        | Apply (s, args) -> Apply (s, List.map (function Type t -> Type (element t) | v -> v) args)
        | Pointer t -> Pointer (element t)
        | Const t -> Const (element t)
        | t -> t
      in
      text_of_type_expr (element w))
    (boxing plan)

let drain_text plan = match plan.release with Drain_with s -> Some s | Ordinary_release -> None


(* The type arguments [ty], an instantiation of [e], gives the parameters
   [e] names, where it is one. *)
let match_instance (type p) (e : type_expr) (ty : p Cpp_ir.Type.t) : (int * p Cpp_ir.Type.t) list option =
  let rec go (e : type_expr) (t : p Cpp_ir.Type.t) acc =
    match (e, t) with
    | Parameter i, t -> Some ((i, t) :: acc)
    | Boxed (i, w), t -> ( match go w t acc with Some acc -> Some acc | None -> Some ((i, t) :: acc) )
    | Name s, External (s', []) | Verbatim s, External (s', []) when s = s' -> Some acc
    | Int i, External (s', []) when Cpp_ir.Integer_type.spelling i = s' -> Some acc
    | Apply (s, args), External (s', ts) when s = s' && List.length args = List.length ts ->
      List.fold_left2
        (fun acc a t ->
          match (acc, a) with
          | None, _ -> None
          | Some acc, Type a -> go a t acc
          | Some acc, Value _ -> Some acc)
        (Some acc) args ts
    | Pointer e, Pointer t | Const e, Const t -> go e t acc
    | _ -> None
  in
  go e ty []

(* The C++ type a type argument of a use stands for, as far as the typed
   mappings say: a mapped head is its canonical type. *)
let rec denoted : type p. p Cpp_ir.Type.t -> p Cpp_ir.Type.t =
 fun t ->
  match t with
  | Entity_application (r, tys, _) when is_type_head r ->
    let p = find r in
    if p.transparent = None then instantiate p.canonical (List.map denoted tys) else t
  | In_namespace (_, t) -> denoted t
  | t -> t

(* Whether the type argument [i] of [tys] is known to be the closed type
   [e]. *)
let is_at (type p) (tys : p Cpp_ir.Type.t list) i e =
  match List.nth_opt tys i with
  | Some t -> (
    let rec closed (t : p Cpp_ir.Type.t) =
      match t with
      | External (_, ts) -> List.for_all closed ts
      | Const t | Pointer t -> closed t
      | _ -> false
    in
    let t = denoted t in
    closed t && match match_instance e t with Some [] -> true | _ -> false )
  | None -> false

(* The plan of the most specific specialisation of [plan] at the type
   arguments [tys] -- every condition of whose holds, and whose conditions
   include every other such one's -- or [plan] where none applies. *)
let at_args : type p. t -> p Cpp_ir.Type.t list -> t =
 fun plan tys ->
  let holds s = List.for_all (fun (i, e) -> is_at tys i e) s.conditions in
  match List.filter holds plan.specialisations with
  | [] -> plan
  | [s] -> s.plan
  | l -> (
    let covers s s' = List.for_all (fun c -> List.mem c s.conditions) s'.conditions in
    match List.find_opt (fun s -> List.for_all (covers s) l) l with
    | Some s -> s.plan
    | None ->
      fail_plan plan
        (Pp.strbrk "two of its TypeMapping instances for particular arguments apply at one use, neither more specific."))

let at plan tys = at_args plan tys

let cpp_type ?boxed plan tys = instantiate ?boxed (at plan tys).canonical tys

let argument_is = is_at

let view plan k tys =
  let v = (at plan tys).views in
  match k with Read_view -> v.read | Write_view -> v.write

let has_view plan k = match k with Read_view -> Option.has_some plan.views.read | Write_view -> Option.has_some plan.views.write

let view_type plan k tys =
  match view plan k tys with
  | Some v -> instantiate v.view_type tys
  | None -> CErrors.anomaly Pp.(str "Crane: a view the typed mapping does not declare.")

let read_from_write plan tys = (at plan tys).views.read_from_write

let view_arguments (type p) plan k (ty : p Cpp_ir.Type.t) : p Cpp_ir.Type.t list option =
  (* The arguments [ty] gives the view type of [vs], where [ty] is an
     instance of it and they select [vs]. *)
  let read_back vs =
    match match k with Read_view -> vs.read | Write_view -> vs.write with
    | None -> None
    | Some v -> (
      match match_instance v.view_type ty with
      | None -> None
      | Some found ->
        let n = List.fold_left (fun n (i, _) -> max n (i + 1)) 0 found in
        let tys = List.init n (fun i -> match List.assoc_opt i found with Some t -> t | None -> Cpp_ir.Type.Any) in
        if (at plan tys).views == vs then Some tys else None )
  in
  List.find_map read_back (List.map (fun s -> s.plan.views) plan.specialisations @ [plan.views])

let type_text plan = text_of_type_expr plan.canonical

let is_event_family g =
  match inductive_of g with
  | Some _ -> false
  | None -> is_type_head g && match (find g).canonical with Name "" -> true | _ -> false

let is_event_constructor g =
  match inductive_of g with Some i -> is_event_family i | None -> false

let () = Cpp_ir.Variables.performs := is_event_constructor

let constructor_count ((mind, i) : inductive) =
  let mib = Global.lookup_mind mind in
  Array.length mib.Declarations.mind_packets.(i).Declarations.mind_consnames

let abstract_use p what =
  fail_plan p
    Pp.(
      strbrk "the type is declared abstract (AbstractInterface), so source code cannot "
      ++ str what ++ str " it;" ++ spc ()
      ++ strbrk "an abstract mapped type is used only through mapped operations.")

let constructor_mapping p k =
  match p.interface with
  | Abstract -> abstract_use p "construct or match on"
  | Algebraic ctors -> (
    match List.find_opt (fun c -> Construct.CanOrd.equal c.source k) ctors with
    | Some c -> c
    | None ->
      fail_plan p
        Pp.(
          str "the constructor" ++ spc ()
          ++ Printer.pr_global (GlobRef.ConstructRef k)
          ++ spc ()
          ++ strbrk "has no constructor mapping in its AlgebraicInterface, but source code uses it." ) )

let constructor_build k =
  let p = find (GlobRef.ConstructRef k) in
  ( match p.interface with Abstract -> abstract_use p "construct" | Algebraic _ -> () );
  (constructor_mapping p k).build

let constructor_template k =
  match constructor_build k with
  | Template t -> t
  | Statements _ ->
    CErrors.anomaly Pp.(str "the statements of an event read as a template: " ++ Printer.pr_global (GlobRef.ConstructRef k))

(* A structured binding of the scrutinee, when that is what the one
   constructor's view says: the canonical type is a [std::pair] (or
   [bsl::pair]) or a [std::tuple] with as many elements as the constructor
   has fields, and field [j] is borrowed as [std::get<j>(%scrut)] (a pair's
   as [%scrut.first], [%scrut.second]) -- what a structured
   binding of a tuple-like type binds its [j]-th name to.  The binding
   form lets an owned scrutinee be taken apart by value
   ({!Cpp_ir.Foreign_template.structured_binding}). *)
let tuple_binding p ((mind, i) as ip) n =
  let arity = (Global.lookup_mind mind).Declarations.mind_packets.(i).Declarations.mind_consnrealdecls.(0) in
  let tuple_like =
    match p.canonical with
    | Apply (("std::pair" | "bsl::pair"), args) -> List.length args = 2 && arity = 2
    | Apply ("std::tuple", args) -> List.length args = arity
    | _ -> false
  in
  if n <> 1 || arity = 0 || not tuple_like then None
  else
    match (constructor_mapping p (ip, 1)).view with
    | Some v
      when List.sort compare (List.map fst v.fields) = List.init arity Fun.id
           && List.for_all
                (fun (j, proj) ->
                  match proj with
                  | Canonical_borrow_projection e ->
                    String.equal e (Printf.sprintf "std::get<%d>(%%scrut)" j)
                    || (j = 0 && String.equal e "%scrut.first")
                    || (j = 1 && String.equal e "%scrut.second")
                  | Owned_projection _ | Read_view_projection _ -> false)
                v.fields ->
      Some
        (Printf.sprintf "const auto& [%s] = %%scrut; %%br0"
           (String.concat ", " (List.init arity (Printf.sprintf "%%b0a%d"))))
    | _ -> None

let lacks_view ip =
  match (find (GlobRef.IndRef ip)).interface with
  | Abstract -> false
  | Algebraic ctors -> List.exists (fun c -> c.view = None) ctors

let match_template ip =
  let p = find (GlobRef.IndRef ip) in
  ( match p.interface with Abstract -> abstract_use p "match on" | Algebraic _ -> () );
  let n = constructor_count ip in
  let branch i =
    let k = (ip, i + 1) in
    let c = constructor_mapping p k in
    match c.view with
    | None ->
      fail_plan p
        Pp.(
          str "the constructor" ++ spc ()
          ++ Printer.pr_global (GlobRef.ConstructRef k)
          ++ spc () ++ strbrk "has no constructor view (ctor_view), but source code matches on it.")
    | Some v ->
      let binder_type j =
        match List.assoc_opt j v.field_types with
        | Some t -> t
        | None -> (
          match List.assoc_opt j v.field_heads with
          | Some g when is_type_head g ->
            let t = type_text (find g) in
            if String.contains t '%' then "auto" else t
          | _ -> "auto" )
      in
      let binds =
        List.map
          (fun (j, proj) ->
            match proj with
            | Canonical_borrow_projection e -> Printf.sprintf "const %s& %%b%da%d = %s; " (binder_type j) i j e
            | Owned_projection e -> Printf.sprintf "%s %%b%da%d = %s; " (binder_type j) i j e
            | Read_view_projection _ ->
              fail_plan p
                (Pp.strbrk
                   "a ReadViewProjection is not supported yet; use \
                    CanonicalBorrowProjection or OwnedProjection."))
          (List.sort (fun (a, _) (b, _) -> compare a b) v.fields)
      in
      (v.test, String.concat "" binds ^ Printf.sprintf "%%br%d" i)
  in
  match tuple_binding p ip n with
  | Some t -> t
  | None ->
  (* The views are tested in the order the interface lists them, so the
     mapping decides which test needs no condition: the last. *)
  let listed =
    match p.interface with
    | Algebraic ctors ->
      List.filter_map
        (fun (c : constructor) -> if Ind.CanOrd.equal (fst c.source) ip then Some (snd c.source - 1) else None)
        ctors
    | Abstract -> []
  in
  let order = listed @ List.filter (fun i -> not (List.mem i listed)) (List.init n Fun.id) in
  let branches = List.map branch order in
  match branches with
  | [] -> ""
  | [(_, body)] -> body
  | _ ->
    let rec chain i = function
      | [] -> ""
      | [(_, body)] -> " else { " ^ body ^ " }"
      | (test, body) :: rest ->
        (if i = 0 then "" else " else ") ^ "if (" ^ test ^ ") { " ^ body ^ " }" ^ chain (i + 1) rest
    in
    chain 0 branches

let component_holds p ~argument x =
  match List.assoc_opt x p.components with Some i -> argument i | None -> false

let copies_cheaply p ~argument =
  match p.copy with
  | Bit_copy -> true
  | Copy_components names -> List.for_all (component_holds p ~argument) names
  | Retain_identity | Duplicate_value | Unknown_copy -> false

let read_style_by_value p ~argument = function
  | Read_by_value -> true
  | Read_by_const_reference -> false
  | Read_by_components names -> List.for_all (component_holds p ~argument) names

let read_by_value p ~argument =
  match p.access with
  | Read_only_value s | Mutable_value s -> read_style_by_value p ~argument s
  | Read_only_handle h | Mutable_handle h -> h = Handle_by_value
  | Explicit_access {explicit_read; _} -> explicit_read = Canonical_by_value

type physical =
  | As_read
  | Physical_value
  | Physical_const_reference
  | Physical_mutable_reference
  | Physical_view of view_kind

let explicit_form = function
  | Some Canonical_by_value -> Physical_value
  | Some Canonical_by_const_reference -> Physical_const_reference
  | Some Canonical_by_mutable_reference -> Physical_mutable_reference
  | Some (Exact_parameter _) | None -> As_read

let write_through p =
  match p.access with
  | Mutable_value _ -> Physical_mutable_reference
  | Mutable_handle _ | Read_only_value _ | Read_only_handle _ -> As_read
  | Explicit_access {explicit_write; _} -> explicit_form explicit_write

let replace_form p =
  match p.access with
  | Mutable_value _ | Mutable_handle _ | Read_only_value _ | Read_only_handle _ -> Physical_mutable_reference
  | Explicit_access {explicit_replace = None; _} -> Physical_mutable_reference
  | Explicit_access {explicit_replace; _} -> explicit_form explicit_replace

let headers g = if is_mapped g then (find g).headers else []

(* Every compiled plan's types, the specialisations' among them, by the
   name at their head: a canonical type with its mapping's own headers, a
   view type with the view's.  A type whose head is a parameter (a local
   [StoredComponent]) names nothing of its own.  Rebuilt when a head is
   compiled. *)
let written_index : (t Core.Ref.Can.Map.t * (string, type_expr * string list) Hashtbl.t) option ref =
  State.cell State.Extraction None

let type_expr_head = function
  | Name s | Verbatim s | Apply (s, _) -> Some s
  | Int t -> Some (Cpp_ir.Integer_type.spelling t)
  | Pointer _ -> Some "*"
  | Const _ -> Some "const"
  | Parameter _ | Boxed _ -> None

let written_type_head (type p) (t : p Cpp_ir.Type.t) =
  match t with
  | External (s, _) -> Some s
  | Pointer _ -> Some "*"
  | Const _ -> Some "const"
  | _ -> None

let written_types () =
  match !written_index with
  | Some (ps, index) when ps == !plans -> index
  | _ ->
    let index = Hashtbl.create 64 in
    let add e hs = Option.iter (fun h -> Hashtbl.add index h (e, hs)) (type_expr_head e) in
    let rec plan p =
      add p.canonical p.type_headers;
      List.iter (fun v -> add v.view_type v.view_headers) (List.filter_map Fun.id [p.views.read; p.views.write]);
      List.iter (fun s -> plan s.plan) p.specialisations
    in
    Core.Ref.Can.Map.iter (fun _ p -> plan p) !plans;
    written_index := Some (!plans, index);
    index

let written_headers t =
  match written_type_head t with
  | None -> []
  | Some h ->
    List.concat_map
      (fun (e, hs) -> if Option.has_some (match_instance e t) then hs else [])
      (Hashtbl.find_all (written_types ()) h)
