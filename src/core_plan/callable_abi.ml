(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names

type ty = Cpp_ir.Lowered.Type.t
type kind = Cpp_ir.Lowered.phase Cpp_ir.Template.Parameter_kind.t

module Template_param = struct
  type t = {
    position : int;
    name : Id.t;
  }

  let position p = p.position
  let name p = p.name
  let equal a b = Int.equal a.position b.position && Id.equal a.name b.name
end

type origin =
  | From_scheme of Core.Scheme.Var.t
  | From_instance of int
  | From_callable of int
  | Derived of Id.t

type minted =
  | Scheme_param of int
  | Instance_param of int
  | Callable_param of int

type write_policy =
  | Writable
  | Deduce_only
  | Defaulted of ty
  | Phantom of ty

let quantified_params ty =
  List.filter_map
    (fun (i, d) ->
      (* A parameter no declaration writes is no quantified parameter: the
         [ReSum] dictionary of an event row, which unfolds to a [forall]
         but has no spelling ({!Base.Type_util.is_skipped_core_type}). *)
      if Base.Type_util.is_skipped_core_type d then None
      else
        match Base.Core_util.core_resolve d with
        | Core.Type.Forall q -> Some (i, q)
        | _ -> None )
    (List.mapi (fun i d -> (i, d)) (Base.Type_util.core_domains ty))

let quantified_tvars ty =
  List.fold_left
    (fun acc (_, q) -> Base.Core_util.IntSet.union (Base.Core_util.core_tvars (Core.Type.Forall q)) acc)
    Base.Core_util.IntSet.empty (quantified_params ty)

module Generic_group = struct
  type 'a t = {
    tag : 'a option;
    group : 'a list;
  }

  let make (instantiation : Core.Instantiation.t) ~tag group =
    {tag = (match instantiation with Tagged -> Some (tag ()) | Deduced -> None); group}

  let arguments g = Stdlib.Option.to_list g.tag @ g.group
end

type template_parameter = {
  id : Template_param.t;
  origin : origin;
  kind : kind;
  write : write_policy;
}

type receiver = {
  dropped : Core.Scheme.Var.t list;
  dropped_names : Id.t list;
  params : ty list;
  ret : ty;
  return_only : Id.t list;
}

type omission =
  | Class_carrier
  | Unmentioned

type signature = {
  params : ty list;
  ret : ty;
}

type t = {
  callee : GlobRef.t;
  head : template_parameter list;
  deduced_callables : Param_pos.orig Param_pos.pos list;
  receiver : receiver option;
  modes : Cpp_ir.Param_mode.t list option;
  signature : signature option;
  variables : (Core.Scheme.Var.t * omission option) list;
      (** every variable of the callee's scheme, with why the convention
          omits it, if it does *)
  relaxations : Head_relaxation.t list;
  core_type : Core.Type.t option;
      (** the callee's Core type the plan was made against: the signature a
          call's head is rebuilt from, before relaxation *)
  applied : int Int.Map.t;
      (** the variables [core_type] applies to arguments, by number, to
          how many ({!Base.Type_util.applied_core_tvar_arities}) *)
  phase : Base.Common.phase;  (** when the plan was decided, for diagnostics *)
}

(* The Core type recorded for [r], if any. *)
let recorded_core_type r = try Some (Base.Table.find_type r) with Not_found -> None

(* The variables the Core type [t] applies, to their arities. *)
let applied_of t =
  Hashtbl.fold Int.Map.add (Base.Type_util.applied_core_tvar_arities (match t with Some t -> [t] | None -> [])) Int.Map.empty

let callee abi = abi.callee
let relaxations abi = abi.relaxations
let declared_head abi = List.map (fun p -> (p.kind, Template_param.name p.id)) abi.head
let template_head abi = abi.head
let receiver abi = abi.receiver

let scheme_variables ?(omitted = fun _ -> None) scheme =
  List.map (fun v -> (v, omitted v)) (Option.cata Core.Scheme.Var.all [] scheme)

let keeps abi v =
  match List.find_opt (fun (v', _) -> Core.Scheme.Var.equal v v') abi.variables with
  | Some (_, Some _) -> false
  | Some (_, None) | None -> true

let keeps_tvar abi i =
  match List.find_opt (fun (v, _) -> Int.equal (Core.Scheme.Var.ordinal v) i) abi.variables with
  | Some (v, _) -> keeps abi v
  | None -> true

let dictionary_carriers abi =
  let mentioned =
    List.fold_left
      (fun n (v, o) -> if o = Some Unmentioned then n else max n (Core.Scheme.Var.ordinal v))
      0 abi.variables
  in
  List.filter_map
    (fun (v, o) -> if o <> None && Core.Scheme.Var.ordinal v <= mentioned then Some v else None)
    abi.variables

(* The first [n] parameters standing for scheme variables are the
   declaration's leading phantoms: no signature mentions them, so nothing
   deduces them, and a call writes them -- as their default, or [void]. *)
let mark_phantoms n head =
  let rec go n = function
    | [] -> []
    | ({origin = From_scheme _; kind; _} as p) :: rest when n > 0 ->
      let filler =
        match (kind : kind) with Typename_default d -> d | _ -> Void
      in
      let p =
        match (kind : kind) with
        | Typename | Typename_default _ -> {p with write = Phantom filler}
        | _ -> p
      in
      p :: go (n - 1) rest
    | p :: rest -> p :: go n rest
  in
  go n head

(* The origin of the parameter [name], from what its builder recorded of
   it in [minted]: a variable the declaration relaxed out of its head, or
   one the scheme has no variable for, declares nothing. *)
let minted_origin ~relaxed ~scheme minted name =
  match List.assoc_opt name minted with
  | Some (Scheme_param i) -> (
    match if relaxed i then None else Option.bind scheme (fun s -> Core.Scheme.Var.of_tvar s i) with
    | Some v -> From_scheme v
    | None -> Derived name )
  | Some (Instance_param k) -> From_instance k
  | Some (Callable_param i) -> From_callable i
  | None -> Derived name

let of_head ?omitted ?(phantom_prefix = 0) ?(relaxed = fun _ -> false) ?(deduced_callables = [])
    ?receiver ?modes ?signature ?(relaxations = []) ?(minted = []) ~callee ~scheme temps =
  let head =
    List.mapi
      (fun position (kind, name) ->
        let origin = minted_origin ~relaxed ~scheme minted name in
        let write =
          match ((kind : kind), origin) with
          | Typename_default d, _ -> Defaulted d
          | _, From_callable _ -> Deduce_only
          | _ -> Writable
        in
        {id = {Template_param.position; name}; origin; kind; write} )
      temps
  in
  { callee;
    head = mark_phantoms phantom_prefix head;
    deduced_callables;
    receiver;
    modes;
    signature;
    variables = scheme_variables ?omitted scheme;
    relaxations;
    core_type = recorded_core_type callee;
    applied = applied_of (recorded_core_type callee);
    phase = Base.Common.get_phase () }

let modes abi = abi.modes
let signature abi = abi.signature

(* A method of an instance's struct belongs to the instance: it has no
   global of its own, and no scheme -- its variables are the method's own
   quantifiers, all named, and the class-typed arguments it takes, which the
   struct's builder records as its dictionaries. *)
let of_instance_method ?minted ~instance (m : Cpp_ir.Lowered.phase Cpp_ir.Field.Method.t) =
  of_head ?minted ~callee:instance ~scheme:None
    ~receiver:
      { dropped = [];
        dropped_names = [];
        params = List.map snd m.params;
        ret = m.return_type;
        return_only = [] }
    m.type_params

let deduces_callable_at abi pos = List.exists (Param_pos.equal pos) abi.deduced_callables

let parameter_of_var abi v =
  List.find_opt
    (fun p ->
      match p.origin with
      | From_scheme v' -> Core.Scheme.Var.equal v v'
      | _ -> false )
    abi.head

let validate abi =
  let positions =
    List.concat
      (List.mapi
         (fun k p ->
           if Template_param.position p.id = k then []
           else [Printf.sprintf "parameter %d out of order" k] )
         abi.head )
  in
  let names = List.map (fun p -> Template_param.name p.id) abi.head in
  let unique_names =
    if List.length (List.sort_uniq Id.compare names) = List.length names then []
    else ["two parameters share a name"]
  in
  let scheme_origins = List.filter_map (fun p -> match p.origin with From_scheme v -> Some v | _ -> None) abi.head in
  let owned =
    List.filter_map
      (fun v ->
        if GlobRef.UserOrd.equal (Core.Scheme.Id.owner (Core.Scheme.Var.owner v)) abi.callee then None
        else Some "a parameter declares another declaration's variable" )
      scheme_origins
  in
  let unique_origins =
    if List.length (List.sort_uniq Core.Scheme.Var.compare scheme_origins) = List.length scheme_origins
    then []
    else ["two parameters declare one variable"]
  in
  positions @ unique_names @ owned @ unique_origins

(* Two plans of one declaration agree when their heads do; a scheme origin
   is compared by its variable's place, as a scheme minted for a declaration
   with none recorded is a new identity each time it is asked for. *)
let same_head a b =
  let origin_key = function
    | From_scheme v -> `Scheme (Core.Scheme.Var.ordinal v)
    | From_instance k -> `Instance k
    | From_callable i -> `Callable i
    | Derived n -> `Derived (Id.to_string n)
  in
  let key p = (Id.to_string (Template_param.name p.id), origin_key p.origin, p.kind, p.write) in
  let receiver_key r =
    ( List.map Core.Scheme.Var.ordinal r.dropped,
      List.map Id.to_string r.dropped_names,
      r.params,
      r.ret,
      List.map Id.to_string r.return_only )
  in
  let variables_key abi = List.map (fun (v, o) -> (Core.Scheme.Var.ordinal v, o)) abi.variables in
  List.equal (fun p q -> key p = key q) a.head b.head
  && List.equal Param_pos.equal a.deduced_callables b.deduced_callables
  && Option.equal ( = ) (Option.map receiver_key a.receiver) (Option.map receiver_key b.receiver)
  && Option.equal (List.equal Cpp_ir.Param_mode.equal) a.modes b.modes
  && Option.equal ( = ) a.signature b.signature
  && variables_key a = variables_key b
  && List.equal Head_relaxation.equal a.relaxations b.relaxations

let equal a b = GlobRef.UserOrd.equal a.callee b.callee && same_head a b

(* The plans by callee; the callables a function with no plan is assumed to
   deduce, by callee; the methods of each instance's struct, by name. *)
type decided = {
  local_plans_ready : bool;
  plans : t GlobRef.Map_env.t;
  assumed : Param_pos.orig Param_pos.pos list Core.Ref.User.Map.t;
  instance_methods : (Id.t * t) list Core.Ref.User.Map.t;
  (* The unit's foreign plans, without dictionaries, by callee. *)
  foreign : t GlobRef.Map_env.t;
  (* How many of them emission found. *)
  foreign_found : int ref;
  (* The unit's plans of class fields called through a concrete instance, by
     field. *)
  projections : t GlobRef.Map_env.t;
  (* How the callables the earlier units of a separate extraction generated
     pass their parameters, by callee: a call into another file passes its
     arguments as the declaration there takes them. *)
  earlier_modes : Cpp_ir.Param_mode.t list GlobRef.Map_env.t;
}

let undecided =
  { local_plans_ready = false;
    plans = GlobRef.Map_env.empty;
    assumed = Core.Ref.User.Map.empty;
    instance_methods = Core.Ref.User.Map.empty;
    foreign = GlobRef.Map_env.empty;
    foreign_found = ref 0;
    projections = GlobRef.Map_env.empty;
    earlier_modes = GlobRef.Map_env.empty }

(* The head of [abi], one line, for a violation report. *)
let describe abi =
  let kind : kind -> string = function
    | Typename -> "typename"
    | Typename_default _ -> "typename="
    | Template n -> Printf.sprintf "template/%d" n
    | Callable_declared _ -> "callable"
    | Invocable _ -> "invocable"
    | Concept _ -> "concept"
  in
  let origin = function
    | From_scheme v -> Printf.sprintf "var %d" (Core.Scheme.Var.ordinal v)
    | From_instance k -> Printf.sprintf "instance %d" k
    | From_callable i -> Printf.sprintf "callable %d" i
    | Derived _ -> "derived"
  in
  String.concat ", "
    (List.map
       (fun p ->
         Printf.sprintf "%s %s (%s)" (kind p.kind)
           (Id.to_string (Template_param.name p.id))
           (origin p.origin) )
       abi.head )

let phase_name = function
  | Base.Common.Plan -> "while planning"
  | Base.Common.Emit -> "while emitting"

(* Reports each of {!validate}'s violations. *)
let validated abi =
  List.iter
    (fun problem ->
      Base.Probe.violation "callable ABI"
        Pp.(str "the plan of " ++ GlobRef.print abi.callee ++ str ": " ++ str problem) )
    (validate abi)

(* [abi], decided after [old], against it. *)
let reproduces old abi =
  if not (same_head old abi) then
    Base.Probe.violation "callable ABI"
      Pp.(
        str "the declaration of " ++ GlobRef.print abi.callee ++ str " was decided with the head <"
        ++ str (describe abi) ++ str "> " ++ str (phase_name abi.phase)
        ++ str " where its plan, decided " ++ str (phase_name old.phase) ++ str ", says <"
        ++ str (describe old) ++ str ">" )

let decide ?(earlier_modes = GlobRef.Map_env.empty) ~callables ~assumed ~instance_methods () =
  let plans =
    List.fold_left
      (fun m abi ->
        validated abi;
        match GlobRef.Map_env.find_opt abi.callee m with
        | Some old -> reproduces old abi; m
        | None -> GlobRef.Map_env.add abi.callee abi m )
      GlobRef.Map_env.empty callables
  in
  let assumed = List.fold_left (fun m (r, ps) -> Core.Ref.User.Map.add r ps m) Core.Ref.User.Map.empty assumed in
  let instance_methods =
    List.fold_left
      (fun m (instance, methods) ->
        List.iter (fun (_, abi) -> validated abi) methods;
        Core.Ref.User.Map.add instance methods m )
      Core.Ref.User.Map.empty instance_methods
  in
  {undecided with local_plans_ready = true; plans; assumed; instance_methods; foreign_found = ref 0; earlier_modes}

let require_local_plans d =
  if not d.local_plans_ready then
    CErrors.anomaly Pp.(str "Crane: generation started before local callables were planned.")

let lookup d r = GlobRef.Map_env.find_opt r d.plans

let call_modes d r =
  match lookup d r with
  | Some abi -> abi.modes
  | None -> GlobRef.Map_env.find_opt r d.earlier_modes

let decided_modes d =
  GlobRef.Map_env.fold
    (fun r abi m -> match abi.modes with Some modes -> GlobRef.Map_env.add r modes m | None -> m)
    d.plans d.earlier_modes

let unplanned what =
  CErrors.anomaly Pp.(what ++ str " has no callable plan: planning the callables missed it.")

let planned d r =
  match lookup d r with
  | Some abi -> abi
  | None -> unplanned Pp.(str "the declaration of " ++ GlobRef.print r)

let instance_method d ~instance name =
  Option.bind (Core.Ref.User.Map.find_opt instance d.instance_methods) (fun methods ->
      List.find_map (fun (n, abi) -> if Id.equal n name then Some abi else None) methods )

let planned_instance_method d ~instance name =
  match instance_method d ~instance name with
  | Some abi -> abi
  | None -> unplanned Pp.(str "the method " ++ Id.print name ++ str " of " ++ GlobRef.print instance)

let check_instance_method d ~instance name abi =
  validated abi;
  reproduces (planned_instance_method d ~instance name) abi

let check d abi =
  validated abi;
  reproduces (planned d abi.callee) abi

let deduces_callable d r pos =
  match lookup d r with
  | Some abi -> deduces_callable_at abi pos
  | None -> List.exists (Param_pos.equal pos) (Option.default [] (Core.Ref.User.Map.find_opt r d.assumed))

(* [abi] with [instances] dictionaries in front of its head, as a call
   passing that many writes it. *)
let with_dictionaries instances abi =
  let dictionaries =
    List.init instances (fun k ->
        let name = Base.Common.tc_instance_id k in
        { id = {Template_param.position = k; name};
          origin = From_instance k;
          kind = Typename;
          write = Writable } )
  in
  let shift p = {p with id = {p.id with Template_param.position = p.id.position + instances}} in
  {abi with head = dictionaries @ List.map shift abi.head}

let foreign ?omitted ?(instances = 0) ?(higher_kinded = fun _ -> false) ?(kept = fun _ -> true)
    ?(reachable = max_int) ?(declared = fun _ -> true) ?(relaxed = fun _ -> false) ?(phantom_prefix = 0) ~callee ~scheme
    () =
  let variables =
    List.map
      (fun v ->
        let name = Base.Common.tvar_id (Core.Scheme.Var.ordinal v) in
        if relaxed (Core.Scheme.Var.ordinal v) then
          ((Typename_default Void : kind), name, Derived name)
        else
          ( (if higher_kinded v then Template 1 else Typename),
            name,
            From_scheme v ) )
      (List.filter declared
         (List.filteri (fun k _ -> k < reachable)
            (List.filter kept (Option.cata Core.Scheme.Var.all [] scheme)) ) )
  in
  let head =
    List.mapi
      (fun position (kind, name, origin) ->
        let write = match (kind : kind) with Typename_default d -> Defaulted d | _ -> Writable in
        {id = {Template_param.position; name}; origin; kind; write} )
      variables
  in
  with_dictionaries instances
    { callee;
      head = mark_phantoms phantom_prefix head;
      deduced_callables = [];
      receiver = None;
      modes = None;
      signature = None;
      variables = scheme_variables ?omitted scheme;
      relaxations = [];
      core_type = recorded_core_type callee;
      applied = applied_of (recorded_core_type callee);
      phase = Base.Common.get_phase () }

let with_foreign d derive callees =
  (* [derive] plans through {!plan}, which must derive afresh rather than
     answer from plans this replaces: it reads plans without them. *)
  let d = {d with foreign = GlobRef.Map_env.empty} in
  let foreign =
    List.fold_left
      (fun m r ->
        match lookup d r with
        | Some {receiver = None; _} -> m
        | Some {receiver = Some _; _} | None -> GlobRef.Map_env.add r (derive r) m )
      GlobRef.Map_env.empty callees
  in
  {d with foreign; foreign_found = ref 0}

(* A method's call is still written as its function's would be, against the
   conventions of a callee generated nowhere, and printed on its receiver
   without the variables the receiver carries or the method dropped
   ({!dropped_positions}). *)
let plan d ?omitted ?(instances = 0) ?higher_kinded ?kept ?reachable ?declared ?relaxed ?phantom_prefix callee
    ~scheme =
  match lookup d callee with
  | Some ({receiver = None; _} as abi) -> abi
  | (Some {receiver = Some _; _} | None) as planned ->
    (* A method declares every variable its receiver does not carry: only
       a function leaves out the ones its type spells nowhere. *)
    let declared = match planned with Some _ -> None | None -> declared in
    let derive () =
      foreign ?omitted ?higher_kinded ?kept ?reachable ?declared ?relaxed ?phantom_prefix ~callee ~scheme ()
    in
    let emitting = match Base.Common.get_phase () with Base.Common.Emit -> true | Base.Common.Plan -> false in
    let base =
      match GlobRef.Map_env.find_opt callee d.foreign with
      | Some base ->
        if emitting then incr d.foreign_found;
        if Base.Probe.checking () && not (same_head base (derive ())) then
          Base.Probe.violation "callable ABI"
            Pp.(str "the foreign plan of " ++ GlobRef.print callee ++ str " differs from the one planned");
        base
      | None when emitting -> unplanned Pp.(str "the callee " ++ GlobRef.print callee)
      | None -> derive ()
    in
    with_dictionaries instances base

let with_projections d derive fields =
  {d with projections = List.fold_left (fun m r -> GlobRef.Map_env.add r (derive r) m) GlobRef.Map_env.empty fields}

let projection d derive x =
  match GlobRef.Map_env.find_opt x d.projections with
  | Some abi ->
    if Base.Probe.checking () && not (same_head abi (derive x)) then
      Base.Probe.violation "callable ABI"
        Pp.(str "the projection plan of " ++ GlobRef.print x ++ str " differs from the one planned");
    abi
  | None -> (
    match Base.Common.get_phase () with
    | Base.Common.Emit -> unplanned Pp.(str "the projection " ++ GlobRef.print x)
    | Base.Common.Plan -> derive x )

let report_foreign d =
  Printf.sprintf "foreign callable plans: %d planned; emission found %d"
    (GlobRef.Map_env.cardinal d.foreign) !(d.foreign_found)

let dropped_positions d r =
  match lookup d r with
  | Some {receiver = Some {dropped; _}; _} -> List.map (fun v -> Core.Scheme.Var.ordinal v - 1) dropped
  | _ -> []

let method_params d r =
  match lookup d r with
  | Some {receiver = Some {params; _}; _} -> Some params
  | _ -> None

let core_type abi = abi.core_type

let applied_tvars d r =
  match lookup d r with
  | Some abi -> abi.applied
  | None -> applied_of (recorded_core_type r)

let planned_core_type d r =
  match lookup d r with
  | Some abi -> Some abi.core_type
  | None -> (
    match GlobRef.Map_env.find_opt r d.foreign with
    | Some abi -> Some abi.core_type
    | None -> Option.map (fun abi -> abi.core_type) (GlobRef.Map_env.find_opt r d.projections) )
