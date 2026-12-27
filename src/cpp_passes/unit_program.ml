(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names


type owner =
  | Source of Base.Entity_id.t
  | Generated of Base.Generated_entity_id.t

let compare_owner a b =
  match (a, b) with
  | Source x, Source y -> Base.Entity_id.compare x y
  | Generated x, Generated y -> Base.Generated_entity_id.compare x y
  | Source _, Generated _ -> -1
  | Generated _, Source _ -> 1

let pp_owner = function
  | Source e -> Base.Entity_id.pp e
  | Generated g -> Base.Generated_entity_id.pp g

module Owner_set = Set.Make (struct
  type t = owner

  let compare = compare_owner
end)

type part =
  | Declaration of int
  | Methods

type id = {
  owner : owner;
  part : part;
}

let compare_id a b = match compare_owner a.owner b.owner with 0 -> compare a.part b.part | c -> c

let pp_id {owner; part} =
  Pp.(pp_owner owner ++ match part with Declaration n -> str "#" ++ int n | Methods -> str "#methods")

module Id_set = Set.Make (struct
  type t = id

  let compare = compare_id
end)

module Id_map = Map.Make (struct
  type t = id

  let compare = compare_id
end)

type helper = {
  helper_id : Base.Generated_entity_id.t;
  helper_decl : Cpp_ir.Lowered.Decl.t;
}

let helper_declaration h = {owner = Generated h.helper_id; part = Declaration 0}

type entity = {
  entity_id : Base.Entity_id.t;
  declarations : id list;
  helpers : helper list;
}

let helper d =
  Option.map
    (fun h -> { helper_id = Base.Generated_entity_id.lifted_helper h; helper_decl = d })
    (Option.bind (Cpp_ir.Globrefs.declared d) Base.Lifted.of_ref)

let dependencies decls =
  let found = ref Base.Entity_id.Set.empty in
  List.iter
    (Cpp_ir.Globrefs.iter (fun r -> found := Base.Entity_id.Set.add (Base.Entity_id.of_ref r) !found))
    decls;
  !found

type job = id * Cpp_ir.Lowered.Decl.t

let job id d : job = (id, d)

type declaration = {
  id : id;
  finished : Cpp_ir.Resolved.Decl.t;
}

type t = {
  entities : entity list;
      (** The source declarations' generations, newest first. *)
  lifted : helper list;
      (** Every helper the generations lifted, newest first. *)
  declarations : declaration list;
      (** The finished declarations, in the order they were finished. *)
  by_id : declaration Id_map.t;
      (** Each finished declaration by its id: how a file's render finds
          it. *)
  demands : Base.Table.header list;
      (** The headers the finished declarations need, sorted, each once. *)
  globals : Names.GlobRef.t list;
      (** The globals the finished declarations write the names of. *)
  promoted : Names.Id.t list;
      (** The promoted type variables the finished declarations write, in
          the order finished. *)
  entry_point : entry_point option;
      (** The [main] a generation called for an [int main()] wrapper
          around, if one did. *)
  dropped : Id_set.t;
      (** The declarations {!without} took out: finished, and not
          written. *)
  converts : refs;
      (** The inductives whose structs keep their conversions between
          instantiations ({!converting}). *)
  lists : refs;
      (** The list-shaped inductives whose structs keep their list factory
          ({!listed}). *)
}

and refs =
  | Every  (** another unit including this one's header may convert or build a list *)
  | Only of Names.GlobRef.t list

and entry_point = {
  name : Names.Id.t;
  struct_ : Names.Id.t option;
  runs_tree : bool;
}

let entities t = List.rev t.entities
let declarations t = t.declarations

let finished t = List.map (fun d -> d.finished) t.declarations

let promoted t = t.promoted


let helpers t =
  List.filter_map
    (fun {id; finished; _} -> match id.owner with Generated h -> Some (h, finished) | Source _ -> None)
    t.declarations

let demands t = t.demands
let globals t = t.globals

(* The owners of an entity and of the helpers it claimed. *)
let entity_owners e =
  List.fold_left
    (fun s h -> Owner_set.add (Generated h.helper_id) s)
    (Owner_set.singleton (Source e.entity_id))
    e.helpers

let entities_owners entities =
  List.fold_left (fun s e -> Owner_set.union s (entity_owners e)) Owner_set.empty entities

let owners t =
  Owner_set.union
    (Owner_set.of_list (List.map (fun h -> Generated h.helper_id) t.lifted))
    (entities_owners t.entities)

(* The declarations the generations recorded in [t] give to finish: each
   entity's own, and the declaration of every helper an entity claimed or
   [t] recorded as lifted. *)
let generated_declarations t =
  let of_entity s (e : entity) =
    List.fold_left (fun s h -> Id_set.add (helper_declaration h) s)
      (Id_set.union s (Id_set.of_list e.declarations)) e.helpers
  in
  List.fold_left (fun s h -> Id_set.add (helper_declaration h) s)
    (List.fold_left of_entity Id_set.empty t.entities) t.lifted

type generation = {
  source_entities : entity list;
  lifted_helpers : helper list;
  main : entry_point option;
  jobs : job list;
}

type uses = {
  used_owners : Owner_set.t;
  used_declarations : Id_set.t;
}

let no_uses = {used_owners = Owner_set.empty; used_declarations = Id_set.empty}

let combine_uses a b =
  {used_owners = Owner_set.union a.used_owners b.used_owners;
   used_declarations = Id_set.union a.used_declarations b.used_declarations}

let equal_uses a b =
  Owner_set.equal a.used_owners b.used_owners
  && Id_set.equal a.used_declarations b.used_declarations

let add_use uses (e : entity) =
  { used_owners = Owner_set.union (entity_owners e) uses.used_owners;
    used_declarations = List.fold_left (fun ids id -> Id_set.add id ids) uses.used_declarations e.declarations }

let observed_uses : uses ref option ref = ref None

let observe_uses f =
  if not (Base.Probe.checking ()) then (f (), no_uses)
  else
    let uses = ref no_uses in
    Base.State.bind observed_uses (Some uses) (fun () ->
      let value = f () in
      (value, !uses))

let record e =
  (match Base.Common.get_phase () with
  | Base.Common.Emit -> Option.iter (fun uses -> uses := add_use !uses e) !observed_uses
  | Base.Common.Plan -> CErrors.anomaly Pp.(str "Crane: a declaration was generated while planning."));
  e

(* A helper is lifted by one generation: the same declaration may be handed
   on -- a method's helpers to the inductive that takes the method -- but a
   second declaration of the same helper is a second generation of it, and
   both would be written. *)
let generation ~entities ~helpers ~entry_point jobs =
  let add_helper seen h =
    match List.find_opt (fun h' -> Base.Generated_entity_id.equal h'.helper_id h.helper_id) seen with
    | None -> h :: seen
    | Some h' ->
      if h'.helper_decl != h.helper_decl then (
        let id = Base.Generated_entity_id.pp h.helper_id in
        Base.Probe.violation "lifted helpers" Pp.(str "two generations lifted the helper " ++ id));
      seen
  in
  let lifted = List.fold_left (fun seen e -> List.fold_left add_helper seen e.helpers) [] entities in
  let lifted_helpers =
    List.fold_left
      (fun seen d -> match helper d with Some h -> add_helper seen h | None -> seen)
      lifted helpers
  in
  {source_entities = entities; lifted_helpers; main = entry_point; jobs}

(* [compare] rather than [=]: a NaN literal is equal to itself. *)
let same_source d d' = d == d' || compare d d' = 0

(* [d] with its structs' conversions between instantiations of their
   templates for the inductives [converts] and no other; and with the
   list factory of the inductives [lists] and of no other. *)
let rec settle ~converts ~lists (d : Cpp_ir.Resolved.Decl.t) : Cpp_ir.Resolved.Decl.t =
  let rec members ~converted ~listed ms = List.filter_map (member ~converted ~listed) ms
  and member ~converted ~listed ((f, v, s) as m : Cpp_ir.Resolved.phase Cpp_ir.Field.member) =
    match f with
    | Cpp_ir.Field.Constructor {from_instantiation = true; _} | Method {is_conversion = true; _} ->
      if converted then Some m else None
    | Method {name; _} when Id.equal name Base.Common.list_factory -> if listed then Some m else None
    | Nested_struct (r, x, ms) -> Some (Cpp_ir.Field.Nested_struct (r, x, members ~converted ~listed ms), v, s)
    | _ -> Some m
  in
  let mem refs r = match refs with Every -> true | Only rs -> List.exists (Base.Common.globref_equal r) rs in
  let members (st : _ Cpp_ir.Struct.t) =
    members ~converted:(mem converts st.ref_) ~listed:(mem lists st.ref_) st.fields
  in
  match d with
  | Cpp_ir.Decl.Template (ps, c, d) -> Template (ps, c, settle ~converts ~lists d)
  | Namespace (w, ds) -> Namespace (w, List.map (settle ~converts ~lists) ds)
  | Struct st -> Struct {st with fields = members st}
  | Merged_struct_members st -> Merged_struct_members {st with fields = members st}
  | d -> d

(* The inductives the declarations [ds] build a list of by the list
   factory. *)
let listed (ds : Cpp_ir.Resolved.Decl.t list) =
  let found = ref [] in
  let rec expr (e : Cpp_ir.Resolved.Expr.t) =
    ( match e with
    | List_literal (r, _, _, _) when not (List.exists (Base.Common.globref_equal r) !found) -> found := r :: !found
    | _ -> () );
    match e with
    (* The parameter types lowering knew a callee by are not written there:
       a parameter that converts is written in the callee's declaration. *)
    | Call (s, f, args) -> Cpp_ir.Children.expr v (Call ({s with params = Unknown}, f, args))
    | e -> Cpp_ir.Children.expr v e
  and stmt s = Cpp_ir.Children.stmt v s
  and v : Cpp_ir.Resolved.phase Cpp_ir.Children.visitor = {expr; stmt; type_ = ignore} in
  List.iter (Cpp_ir.Children.decl v) ds;
  !found

(* Whether the declarations [ds] of the unit [u], their conversions
   between instantiations dropped, write anything a value may be converted
   to another instantiation of its type at: the erased type or a type built
   on it (what needs obj.h), which a value of any instantiation is boxed
   into and recovered from; a conversion or a box; or a construction of a
   generated type at type arguments, or of a type variable, from one value.
   A program that writes none of them gives every value the type it is
   used at, so it calls no conversion. *)
let converted u (ds : Cpp_ir.Resolved.Decl.t list) =
  let ds = List.map (settle ~converts:(Only []) ~lists:(Only [])) ds in
  let erases d = List.mem (Base.Table.Runtime Cpp_ir.Crane_rt.obj_header) (Demands.of_decl u d) in
  let exception Found in
  let rec converts_to (t : Cpp_ir.Resolved.Type.t) =
    match t with
    | In_namespace (_, t) -> converts_to t
    | Entity_application (GlobRef.IndRef _ as g, _ :: _, _) -> not (Base.Table.is_custom g)
    | Variable _ -> true
    | _ -> false
  in
  let rec expr (e : Cpp_ir.Resolved.Expr.t) =
    match e with
    | Cpp_ir.Expr.Convert _ | Box _ -> raise_notrace Found
    | Converting_construct (t, [_]) when converts_to t -> raise_notrace Found
    | e -> Cpp_ir.Children.expr v e
  and stmt s = Cpp_ir.Children.stmt v s
  and v : Cpp_ir.Resolved.phase Cpp_ir.Children.visitor = {expr; stmt; type_ = ignore} in
  List.exists erases ds
  || match List.iter (Cpp_ir.Children.decl v) ds with () -> false | exception Found -> true

(* The inductives whose structs the declarations [ds] may convert a value
   of to another instantiation of: one written at a type argument that is,
   or holds, the erased type, as a type or as a constructor's or list
   factory's type arguments (a value of any instantiation is boxed into it
   and recovered from it, so it converts both ways); one a conversion
   ([crane_convert<T>], or a construction from one value) is written to; and
   one a data field of such an inductive holds at type arguments, which its
   conversion converts in turn.  A conversion written to a type variable
   may be to any of them: then [Every].  Any other inductive's values are
   used at the type they are built at, and it keeps no conversion. *)
let converting_in (ds : Cpp_ir.Resolved.Decl.t list) =
  let ds = List.map (settle ~converts:(Only []) ~lists:(Only [])) ds in
  let found = ref [] in
  let add g =
    match g with
    | GlobRef.IndRef _ when not (Base.Table.is_custom g || List.exists (Base.Common.globref_equal g) !found) ->
      found := g :: !found
    | _ -> ()
  in
  let exception Any_instantiation in
  (* The type aliases [ds] declare, which a type written at an alias hides
     the inductives of. *)
  let aliases = ref [] in
  let rec alias (d : Cpp_ir.Resolved.Decl.t) =
    match d with
    | Template (_, _, d) -> alias d
    | Namespace (_, ds) -> List.iter alias ds
    | Type_alias {name; rhs = Some rhs; _} -> aliases := (name, rhs) :: !aliases
    | _ -> ()
  in
  List.iter alias ds;
  let alias_of g = List.find_map (fun (r, t) -> if Base.Common.globref_equal r g then Some t else None) !aliases in
  (* Whether [t] is or holds the erased type, through the aliases it is
     written at: [List<token>], where [token] is [SigT<S, crane::obj>].  An
     alias is entered once: a module's [t] may be written at itself. *)
  let rec erased_past seen t =
    Cpp_ir.Children.exists_type
      (function
        | Cpp_ir.Type.Erased _ | Any | Rebind _ -> true
        | External (name, _) -> String.equal name Cpp_ir.Crane_rt.constant_tc
        | Entity_application (g, _, _) ->
          (not (List.exists (Base.Common.globref_equal g) seen))
          && ( match alias_of g with Some rhs -> erased_past (g :: seen) rhs | None -> false )
        | _ -> false )
      t
  in
  let erased = erased_past [] in
  (* [t] holds every inductive written in it at type arguments, through the
     aliases it is written at. *)
  let rec held (t : Cpp_ir.Resolved.Type.t) =
    ( match t with
    | Entity_application (g, _ :: _, _) -> (
      add g;
      match alias_of g with Some rhs -> held rhs | None -> () )
    | _ -> () );
    Cpp_ir.Children.type_children held t
  in
  let rec type_ (t : Cpp_ir.Resolved.Type.t) =
    ( match t with
    | Entity_application (g, args, _) when List.exists erased args -> (
      add g;
      match alias_of g with Some rhs -> held rhs | None -> () )
    | _ -> () );
    Cpp_ir.Children.type_children type_ t
  in
  let rec target (t : Cpp_ir.Resolved.Type.t) =
    match t with
    | In_namespace (_, t) | Const t | Reference (_, t) -> target t
    | Entity_application (g, _ :: _, _) -> add g
    | Variable _ -> raise_notrace Any_instantiation
    | _ -> ()
  in
  let rec expr (e : Cpp_ir.Resolved.Expr.t) =
    ( match e with
    | Cpp_ir.Expr.Convert (t, _) | Converting_construct (t, [_]) -> target t
    (* An instantiation written as a constructor's or a list factory's type
       arguments rather than as a type. *)
    | Entity (GlobRef.ConstructRef (ind, _), ts, _) when List.exists erased ts -> add (GlobRef.IndRef ind)
    | List_literal (r, _, Some t, _) when erased t -> add r
    | _ -> () );
    match e with
    (* The parameter types lowering knew a callee by are not written there:
       a parameter that converts is written in the callee's declaration. *)
    | Call (s, f, args) -> Cpp_ir.Children.expr v (Call ({s with params = Unknown}, f, args))
    | e -> Cpp_ir.Children.expr v e
  and stmt s = Cpp_ir.Children.stmt v s
  and v : Cpp_ir.Resolved.phase Cpp_ir.Children.visitor = {expr; stmt; type_} in
  (* The types each struct's data fields are written at. *)
  let fields = ref [] in
  let rec member r ((f, _, _) : Cpp_ir.Resolved.phase Cpp_ir.Field.member) =
    match f with
    | Data (_, t) | Entity_data (_, t) -> fields := (r, t) :: !fields
    | Nested_struct (_, _, ms) -> List.iter (member r) ms
    | Deferred_struct d -> List.iter (fun (_, t) -> fields := (r, t) :: !fields) d.fields
    | _ -> ()
  in
  let rec structs (d : Cpp_ir.Resolved.Decl.t) =
    match d with
    | Template (_, _, d) -> structs d
    | Namespace (_, ds) -> List.iter structs ds
    | Struct st | Merged_struct_members st -> List.iter (member st.ref_) st.fields
    | _ -> ()
  in
  List.iter structs ds;
  match List.iter (Cpp_ir.Children.decl v) ds with
  | exception Any_instantiation -> Every
  | () ->
    let rec close done_ =
      match List.filter (fun g -> not (List.exists (Base.Common.globref_equal g) done_)) !found with
      | [] -> Only !found
      | todo ->
        List.iter
          (fun g -> List.iter (fun (r, t) -> if Base.Common.globref_equal r g then held t) !fields)
          todo;
        close (todo @ done_)
    in
    close []

(* {!converting_in}, and no inductive in a program {!converted} finds
   nothing in. *)
let converting u ds = if converted u ds then converting_in ds else Only []

let finish ~check_control u generation =
  let finished = ref [] in
  let sources = ref Id_map.empty in
  List.iter
    (fun (id, d) ->
      match Id_map.find_opt id !sources with
      | Some d' ->
        if Base.Probe.checking () && not (same_source d d') then
          Base.Probe.violation "unit program" Pp.(str "two declarations finished as " ++ pp_id id)
      | None ->
        (* Passes that ask a per-function setting ({!Base.Table.reuse_here}) ask
           it of the entity the declaration was generated for. *)
        let owner_ref =
          match id.owner with
          | Source e -> Some (Base.Entity_id.to_ref e)
          | Generated g -> Option.map Base.Entity_id.to_ref (Base.Generated_entity_id.owner g)
        in
        let finish () = Pipeline.finish ~check_control u d in
        let f = match owner_ref with Some r -> Base.Table.with_decl_ref r finish | None -> finish () in
        Base.Probe.hit "cpp_ir" (fun () -> "converted");
        finished := (id, f) :: !finished;
        sources := Id_map.add id d !sources )
    generation.jobs;
  (* Another unit including this one's header may convert where this one
     does not. *)
  let converts = if Base.Table.modular () then Every else converting u (List.map snd !finished) in
  let lists = if Base.Table.modular () then Every else Only (listed (List.map snd !finished)) in
  let declarations = List.rev_map (fun (id, f) -> {id; finished = settle ~converts ~lists f}) !finished in
  let newest_first f = List.fold_left (fun acc d -> List.rev_append (f d.finished) acc) [] declarations in
  { entities = List.rev generation.source_entities;
    lifted = generation.lifted_helpers;
    entry_point = generation.main;
    dropped = Id_set.empty;
    declarations;
    by_id = List.fold_left (fun m d -> Id_map.add d.id d m) Id_map.empty declarations;
    demands = List.sort_uniq compare (newest_first (Demands.of_decl u));
    globals = newest_first Demands.globals_of_decl;
    promoted = List.rev (newest_first Demands.promoted_of_decl);
    converts;
    lists }

let without u drop t =
  let dropped_entity = function
    | Source e -> drop e
    | Generated g -> Stdlib.Option.fold ~none:false ~some:drop (Base.Generated_entity_id.owner g)
  in
  let entities = List.filter (fun e -> not (drop e.entity_id)) t.entities in
  let lifted = List.filter (fun h -> not (dropped_entity (Generated h.helper_id))) t.lifted in
  let kept, gone = List.partition (fun d -> not (dropped_entity d.id.owner)) t.declarations in
  (* What was dropped may have been all that converts, or all that builds
     a list literal. *)
  let finished = List.map (fun d -> d.finished) kept in
  let converts = if Base.Table.modular () then Every else converting u finished in
  let lists = if Base.Table.modular () then Every else Only (listed finished) in
  let kept =
    if converts = t.converts && lists = t.lists then kept
    else List.map (fun d -> {d with finished = settle ~converts ~lists d.finished}) kept
  in
  let collect f = List.concat_map (fun d -> f d.finished) kept in
  { t with
    entities;
    lifted;
    declarations = kept;
    by_id = List.fold_left (fun m d -> Id_map.add d.id d m) Id_map.empty kept;
    converts;
    lists;
    demands = List.sort_uniq compare (collect (Demands.of_decl u));
    globals = collect Demands.globals_of_decl;
    promoted = collect Demands.promoted_of_decl;
    dropped = List.fold_left (fun s d -> Id_set.add d.id s) t.dropped gone }

let check_finished t =
  if Base.Probe.checking () then begin
    let generated = generated_declarations t in
    let finished = Id_set.of_list (List.map (fun d -> d.id) t.declarations) in
    let show s = Pp.(prlist_with_sep (fun () -> str ", ") pp_id (Id_set.elements s)) in
    let ungenerated = Id_set.diff finished generated in
    if not (Id_set.is_empty ungenerated) then
      Base.Probe.violation "unit program"
        Pp.(str "declarations finished that no generation of the unit gave: " ++ show ungenerated);
    let unfinished = Id_set.diff generated finished in
    if not (Id_set.is_empty unfinished) then
      Base.Probe.violation "unit program" Pp.(str "declarations generated and not finished: " ++ show unfinished)
  end

let entry_point program = program.entry_point

let finishes_as ~check_control u program d f =
  compare f (settle ~converts:program.converts ~lists:program.lists (Pipeline.finish ~check_control u d)) = 0

let find_declaration program id = Id_map.find_opt id program.by_id

let find program id = Option.map (fun d -> d.finished) (find_declaration program id)

let refinish ~check_control u program jobs =
  List.iter
    (fun (id, d) ->
      match find program id with
      | Some f when finishes_as ~check_control u program d f -> ()
      | None when Id_set.mem id program.dropped -> ()
      | Some _ | None ->
        CErrors.anomaly
          Pp.(str "Crane: a declaration was finished differently again in the reverse order.") )
    jobs

let check_against_plan ~declares program uses =
  if Base.Probe.checking () then
    let emitted = Owner_set.union (owners program) uses.used_owners in
    let planned = function
      | Source e -> declares (Base.Entity_id.to_ref e)
      | Generated g -> (
        match Base.Generated_entity_id.owner g with
        | None -> true
        | Some e -> declares (Base.Entity_id.to_ref e) || Owner_set.mem (Source e) emitted )
    in
    let unplanned = Owner_set.filter (fun id -> not (planned id)) emitted in
    if not (Owner_set.is_empty unplanned) then
      CErrors.anomaly
        Pp.(
          str "Crane: emission generated entities the plan does not account for: "
          ++ prlist_with_sep (fun () -> str ", ") pp_owner (Owner_set.elements unplanned))

let check_against_ahead program uses =
  if Base.Probe.checking () then
    let ahead = List.fold_left add_use no_uses program.entities in
    if not (equal_uses ahead uses) then
      let show pp elements s = Pp.(prlist_with_sep (fun () -> str ", ") pp (elements s)) in
      let owners = show pp_owner Owner_set.elements and ids = show pp_id Id_set.elements in
      CErrors.anomaly
        Pp.(
          str "Crane: the files took other entities than were generated ahead of them; ahead only: "
          ++ owners (Owner_set.diff ahead.used_owners uses.used_owners)
          ++ str " "
          ++ ids (Id_set.diff ahead.used_declarations uses.used_declarations)
          ++ str "; taken only: "
          ++ owners (Owner_set.diff uses.used_owners ahead.used_owners)
          ++ str " "
          ++ ids (Id_set.diff uses.used_declarations ahead.used_declarations) )
