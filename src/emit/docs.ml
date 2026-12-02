(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The documentation the header writes: which comment each declaration
    gets, and its text as Doxygen reads it.

    A declaration is documented once, where a reader of the header meets
    it: its declaration in the header.  An out-of-line definition, in the
    implementation file or after the declaration in the header, writes no
    comment; neither does the factory of a constructor, whose alternative's
    struct carries the constructor's comment.  The comment is the one Rocq's
    sources give the declaration's identity ({!Base.Doc_comments}),
    translated to Doxygen Markdown ({!Base.Doc_markup}) with its references
    resolved here, followed by a [@tparam] line for each template parameter
    Crane introduced that the reader cannot see in the Rocq source.  The
    printer spells what this returns and decides nothing. *)

open Names
module I = Cpp_ir

type ty = I.Resolved.Type.t
type tparams = I.Resolved.phase I.Template.parameters

(** What a comment documents. *)
type subject =
  | Global of GlobRef.t  (** a type, a constructor's alternative, a field, a value *)
  | Callable of {
      ref_ : GlobRef.t;
      params : (Id.t * ty) list;
      type_params : tparams;
    }  (** a function or method, its parameters as C++ names them *)
  | Module of ModPath.t  (** a module's struct or a module type's concept *)

(** {2 References} *)

(** The directory path a module path's declarations are named under. *)
let rec dirpath_of = function
  | MPfile dp -> Some dp
  | MPdot (mp, l) -> Option.map (fun dp -> Libnames.add_dirpath_suffix dp (Label.to_id l)) (dirpath_of mp)
  | MPbound _ -> None

(** [mp] and the modules enclosing it, innermost first. *)
let rec enclosing = function
  | MPdot (up, _) as mp -> mp :: enclosing up
  | mp -> [mp]

(** The names of the modules from a library's file down to [mp], as C++
    spells them. *)
let rec labels = function
  | MPdot (mp, l) -> labels mp @ [Base.Common.modular_rename (Label.to_id l)]
  | MPfile _ | MPbound _ -> []

let identifier s = try Some (Id.of_string s) with CErrors.UserError _ | Invalid_argument _ -> None

(** The C++ name of the constant or inductive a reference [text] in the
    comment on [subject] names, read as Rocq reads a name from inside
    [scope]: in [scope], then in each module enclosing it, a declaration
    ahead of [subject] first, then [subject] itself, then one after it.
    Written as the modules nest from the library down, which is how the
    unit's structs nest.  A constructor is not named: its C++ spelling is
    its inductive's to decide. *)
let entity ~subject scope text =
  let ids = List.map identifier (String.split_on_char '.' text) in
  match List.rev ids with
  | Some last :: rev_quals when List.for_all Option.has_some rev_quals ->
    let quals = List.rev_map Option.get rev_quals in
    let found =
      List.filter_map
      (fun mp ->
        Option.bind (dirpath_of mp) (fun dp ->
            let dp = List.fold_left Libnames.add_dirpath_suffix dp quals in
            match Nametab.global_of_path (Libnames.make_path dp last) with
            | (GlobRef.ConstRef _ | IndRef _) as r ->
              Some (r, String.concat "::" (labels mp @ List.map Base.Common.modular_rename (quals @ [last])))
            | ConstructRef _ | VarRef _ -> None
            | exception Not_found -> None ) )
      (enclosing scope)
    in
    let rank (r, _) =
      match subject with
      | None -> 0
      | Some s -> if Base.Doc_comments.declared_before r ~before:s then 0 else if GlobRef.UserOrd.equal r s then 1 else 2
    in
    Option.map snd (List.fold_left (fun best c -> match best with Some b when rank b <= rank c -> best | _ -> Some c) None found)
  | _ -> None

(** The parameter of [params] a reference [text] names: by its C++ name,
    which is the Rocq name escaped ({!Base.Common.modular_rename}). *)
let parameter params text =
  Option.bind (identifier text) (fun id ->
      let escaped = Base.Common.modular_rename id in
      List.find_map
        (fun (p, _) ->
          let p = Id.to_string p in
          if String.equal p text || String.equal p escaped then Some p else None )
        params )

let resolver ?subject ~params ~scope text : Base.Doc_markup.reference =
  match parameter params text with
  | Some p -> Parameter p
  | None -> (
    match Option.bind scope (fun scope -> entity ~subject scope text) with
    | Some e -> Entity e
    | None -> Code )

(** {2 Template parameters} *)

let rec strip_reference : ty -> ty = function
  | Reference (_, t) | Const t -> strip_reference t
  | t -> t

(** A [@tparam] line for a template parameter Crane introduced: a type
    class's instance, unless its name says which class it is an instance of
    ({!Cpp_passes.Template_names}), or the type of a callable parameter,
    unless its name is the parameter's, capitalised. *)
let tparam_line params ((kind : I.Resolved.phase I.Template.Parameter_kind.t), id) =
  let tparam what = Some (Printf.sprintf "@tparam %s %s" (Id.to_string id) what) in
  match kind with
  | Concept (cls, _) ->
    let cls = Id.to_string (Nametab.basename_of_global cls) in
    if String.starts_with ~prefix:(String.capitalize_ascii cls) (Id.to_string id) then None
    else tparam ("instance of class " ^ cls)
  | Invocable _ -> (
    match List.find_opt (fun (_, t) -> I.Type.is_variable_named id (strip_reference t)) params with
    | Some (p, _) when String.equal (String.capitalize_ascii (Id.to_string p)) (Id.to_string id) -> None
    | Some (p, _) -> tparam ("callable for parameter @p " ^ Id.to_string p)
    | None -> None )
  | Typename | Typename_default _ | Template _ -> None

(** Whether a template parameter is a type class's instance, which the
    reader of an undocumented declaration needs explained too: a callable's
    type is plain from the parameter it types. *)
let is_dictionary : I.Resolved.phase I.Template.Parameter_kind.t -> bool = function
  | Concept _ -> true
  | Invocable _ | Typename | Typename_default _ | Template _ -> false

(** {2 Comments} *)

(** The module a global is declared in. *)
let scope_of : GlobRef.t -> _ = function
  | ConstRef c -> Some (Constant.modpath c)
  | IndRef (mind, _) | ConstructRef ((mind, _), _) -> Some (MutInd.modpath mind)
  | VarRef _ -> None

(** The lines documenting [subject], as Doxygen Markdown. *)
let lines subject =
  let translate ?headings ?subject ~params ~scope = function
    | None -> []
    | Some text -> Base.Doc_markup.translate ?headings ~full_stops:true ~resolve:(resolver ?subject ~params ~scope) text
  in
  match subject with
  | Global r -> translate ~subject:r ~params:[] ~scope:(scope_of r) (Base.Doc_comments.of_global r)
  | Callable {ref_; params; type_params} -> (
    let text = translate ~subject:ref_ ~params ~scope:(scope_of ref_) (Base.Doc_comments.of_global ref_) in
    let shown = if text = [] then List.filter (fun (k, _) -> is_dictionary k) type_params else type_params in
    match List.filter_map (tparam_line params) shown with
    | [] -> text
    | tags -> if text = [] then tags else text @ ("" :: tags) )
  | Module mp ->
    (* The comment is written outside the module, and reads names there. *)
    let outside = match mp with MPdot (up, _) -> Some up | MPfile _ | MPbound _ -> None in
    translate ~headings:true ~params:[] ~scope:outside (Base.Doc_comments.of_module mp)

(** A comment in the header, nothing in the implementation file. *)
let in_header (ctx : Unit_plan.Cpp_state.render_ctx) lines =
  match ctx.file with
  | Base.Common.Impl -> []
  | Intf -> Lazy.force lines

let comment ctx subject = Base.Doc_markup.comment (in_header ctx (lazy (lines subject)))

(** The parameters a function's shape names. *)
let named_params : _ I.Function.shape -> _ = function
  | Definition (params, _) -> params
  | Declaration params -> List.filter_map (fun (p, t) -> Option.map (fun p -> (p, t)) p) params

(** The subject of a declaration written at [ctx] under the template
    parameters [type_params], if it documents one.  A function is
    documented by its declaration, or by its definition where nothing
    declares it first: a lifted helper, a definition after its declaration
    and a member defined outside its struct are not. *)
let rec subject_of (ctx : Unit_plan.Cpp_state.render_ctx) type_params (d : I.Resolved.Decl.t) =
  match d with
  | Template (ps, _, inner) -> subject_of ctx (type_params @ ps) inner
  | Function {path = {outer = (GlobRef.ConstRef _ as ref_), _; _}; shape; after_declaration = false; _}
    when (match shape with
         | Declaration _ -> true
         | Definition _ -> ctx.in_struct || Option.is_empty (Unit_plan.Cpp_names.out_of_line_scope ctx ref_)) ->
    Some (Callable {ref_; params = named_params shape; type_params})
  | Struct {ref_ = r; _} | Variable {ref_ = r; _} | Concept (r, _) | Type_alias {name = r; _} | Enum {ref_ = r; _} ->
    Some (Global r)
  | Function _ | Namespace _ | Static_assert _ | Struct_forward_declaration _ | Merged_struct_members _
  | Member_definition _ ->
    None

(** The comment above the declaration [d] written at [ctx]. *)
let decl ctx d = match subject_of ctx [] d with Some s -> comment ctx s | None -> Pp.mt ()

(** The comment above the struct member [f] written at [ctx]; [out_of_line]
    when it is the member's definition outside its struct.  A method made
    from a function, which takes its receiver as [this], is documented as
    the function; an instance's static method, made from the whole
    instance, stands for no declaration of its own, and a constructor's
    static factory is documented by the constructor's alternative. *)
let member ctx ~out_of_line (f : I.Resolved.phase I.Field.t) =
  match f with
  | _ when out_of_line -> Pp.mt ()
  | Method {globref = Some ref_; receiver = Instance _; params; type_params; _} ->
    comment ctx (Callable {ref_; params; type_params})
  | Entity_data (r, _) | Nested_struct (r, _, _) | Deferred_struct {ctor = r; _} -> comment ctx (Global r)
  | Method _ | Data _ | Constructor _ | Destructor _ | Nested_type_alias _ | Out_of_line_declaration _
  | Deleted_default_constructor | Defaulted_special_members ->
    Pp.mt ()

(** The comment after the enumerator of the constructor [r], on its line. *)
let enumerator ctx r = Base.Doc_markup.trailing (in_header ctx (lazy (lines (Global r))))

(** The comment above the struct of the module, or the concept of the
    module type, [mp]. *)
let module_ ctx mp = comment ctx (Module mp)

(** The [@file] block opening the header of a unit extracted from the
    library [dp]: the comment opening the library's file, its headings read
    as headings.  Always written, so that Doxygen documents the file's
    declarations at namespace scope. *)
let file dp =
  let text =
    match Base.Doc_comments.of_library dp with
    | None -> []
    | Some text -> Base.Doc_markup.translate ~headings:true ~full_stops:true ~resolve:(resolver ~params:[] ~scope:(Some (MPfile dp))) text
  in
  Base.Doc_markup.comment ("@file" :: text)
