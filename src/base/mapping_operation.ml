(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** See [mapping_operation.mli]. *)

open Names
open Mapping_descriptor

type purity = Pure | Effectful | Opaque

type view_texts = {
  from_canonical : string;
  read_from_write : string option;
  materialise : string option;
}

type view_conversions = {
  kind : Mapping_plan.view_kind;
  mapped : Names.GlobRef.t;
  texts : view_texts;
  specialised : ((int * Mapping_plan.type_expr) list * view_texts) list;
}

type argument = {
  name : string;
  use : input_use;
  position : int;
  binder : int;
  in_place : bool;
  view : view_conversions option;
  integer : Cpp_ir.Integer_type.t option;
  machine_integer : (GlobRef.t * string) option;
}

type call_slot = Argument of argument | Instance of int

type body = Structured of Mapping_term.t | Statements of Mapping_term.stmt list | Text of string | Unsupported of string

type t = {
  instance : GlobRef.t;
  source : GlobRef.t;
  body : body;
  resolve_initialiser : Cpp.term -> Mapping_term.t;
  arguments : argument list;
  binder_count : int;
  call_slots : call_slot list;
  result : result_spec;
  result_view : view_conversions option;
  facts : operation_fact list;
  purity : purity;
  headers : string list;
}

let is_operation_head g = Mapping_discovery.has_operation_mapping g

let fail_operation g detail =
  CErrors.user_err
    Pp.(hov 0 (str "Crane: the operation mapping of" ++ spc () ++ Printer.pr_global g ++ str ":" ++ spc () ++ detail))

let starts_at text i s =
  let k = String.length s in
  i + k <= String.length text && String.sub text i k = s

(* [text] with each [%name(x)] hole replaced by [f name x]. *)
let compile_template ~fail ~arg ~stored text =
  let n = String.length text in
  let b = Buffer.create n in
  let named hole i k =
    let close = try String.index_from text i ')' with Not_found -> n in
    let start = i + String.length hole in
    let x = String.trim (String.sub text start (max 0 (close - start))) in
    Buffer.add_string b (k x);
    close + 1
  in
  let rec go i =
    if i >= n then ()
    else if starts_at text i "%arg(" then go (named "%arg(" i (fun x -> Printf.sprintf "%%a%d" (arg x)))
    else if starts_at text i "%stored(" then go (named "%stored(" i (fun x -> Printf.sprintf "%%t%d" (stored x)))
    else if starts_at text i "%tmp" && i + 4 < n && text.[i + 4] >= '0' && text.[i + 4] <= '9' then
      fail
        (Pp.strbrk
           "operation_cpp uses a fresh-name hole (%tmpN), which operation \
            templates do not support yet; use a WithBody construction and \
            assign %result instead.")
    else (
      Buffer.add_char b text.[i];
      go (i + 1) )
  in
  go 0;
  Buffer.contents b

(* The type parameter of the operation that component [c] of a mapped type
   is stored at, searched in [candidates] in order: the first mapped type
   declaring [c] decides. *)
let stored_parameter ~fail sigma (binders : Mapping_discovery.operation_binders) candidates c =
  let parameter_of id =
    List.find_map
      (fun (b : Mapping_discovery.operation_binder) ->
        match b.role with
        | Type_parameter m when Id.equal b.binder_id id -> Some m
        | _ -> None)
      binders.binders
  in
  let declaring t =
    let head, args = EConstr.decompose_app_list sigma t in
    let g =
      match EConstr.kind sigma head with
      | Constr.Ind (i, _) -> Some (GlobRef.IndRef i)
      | Constr.Const (k, _) -> Some (GlobRef.ConstRef k)
      | _ -> None
    in
    match g with
    | Some g when Mapping_plan.is_type_head g -> (
      match List.assoc_opt c (Mapping_plan.find g).component_binders with
      | Some p -> Some (g, List.nth_opt args p)
      | None -> None )
    | _ -> None
  in
  let rec inside t =
    match declaring t with
    | Some r -> Some r
    | None -> List.find_map inside (snd (EConstr.decompose_app_list sigma t))
  in
  let found =
    List.find_map (fun (whole, t) -> if whole then declaring t else inside t) candidates
  in
  match found with
  | None ->
    fail
      (Pp.strbrk
         (Printf.sprintf
            "operation_cpp uses %%stored(%s), but neither the type of an \
             argument nor the result type is a mapped type declaring a \
             component \"%s\"."
            c c))
  | Some (g, arg) -> (
    (* A type family parameter applied to terms ([V idx]) is the type
       variable [V]: extraction drops a type variable's term arguments. *)
    let head = Option.map (fun a -> EConstr.kind sigma (fst (EConstr.decompose_app sigma a))) arg in
    match head with
    | Some (Constr.Var id) when Option.has_some (parameter_of id) -> Option.get (parameter_of id)
    | _ ->
      fail
        Pp.(
          strbrk (Printf.sprintf "operation_cpp uses %%stored(%s), the component of" c)
          ++ spc () ++ Printer.pr_global g ++ spc ()
          ++ strbrk
               "found first, but its type there is not one of the operation's \
                type parameters, so Crane cannot name its C++ type in the \
                template.") )

(* Whether an operation's result type is [unit], or a monad's at it. *)
let yields_unit sigma t =
  let is_unit t =
    match EConstr.kind sigma t with
    | Constr.Ind (i, _) -> Rocqlib.check_ref "core.unit.type" (GlobRef.IndRef i)
    | _ -> false
  in
  let _, args = EConstr.decompose_app_list sigma t in
  is_unit t || match List.rev args with last :: _ -> is_unit last | [] -> false

let compile g =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let binders = Mapping_discovery.operation_binders env sigma g in
  let sigma = binders.binders_sigma in
  let resolved =
    match Mapping_discovery.resolve_operation_mapping binders.binders_env sigma binders.generic_use with
    | Some r -> r
    | None ->
      fail_operation g
        (Pp.strbrk
           "no OperationMapping instance applies to every instantiation of \
            its parameters; an instance for one particular instantiation is \
            not supported yet.")
  in
  let m = resolved.operation_mapping in
  let fail detail =
    fail_operation g Pp.(str "the instance" ++ spc () ++ Printer.pr_global resolved.operation_instance ++ spc () ++ detail)
  in
  let runtime =
    List.filter_map
      (fun ((b : Mapping_discovery.operation_binder), k) ->
        match b.role with Runtime pos -> Some (b, k, pos) | _ -> None)
      (List.mapi (fun k b -> (b, k)) binders.binders)
  in
  let purity, specs, result, facts =
    match m.operation_contract with
    | Pure_operation (a, r, f) -> (Pure, Some a, r, f)
    | Effectful_operation (a, r, f) -> (Effectful, Some a, r, f)
    | Opaque_operation -> (Opaque, None, Return_opaque, [])
  in
  (* Whether an argument used as [use] at a binder of type [t] is passed to
     the template as a mutable lvalue: a [Replace] of a mapped type, or a
     write of one whose write-through form is [T&]. *)
  let rec mapped_head t =
    let head, args = EConstr.decompose_app_list sigma t in
    let mapped g =
      match (Mapping_plan.find g).transparent with
      (* Mapped to one of its type arguments: that argument's type. *)
      | Some k -> Option.bind (List.nth_opt args k) mapped_head
      | None -> Some g
    in
    match EConstr.kind sigma head with
    | Constr.Ind (i, _) when Mapping_plan.is_type_head (GlobRef.IndRef i) -> mapped (GlobRef.IndRef i)
    | Constr.Const (k, _) when Mapping_plan.is_type_head (GlobRef.ConstRef k) -> mapped (GlobRef.ConstRef k)
    | _ -> None
  in
  (* The view an argument used as [use] at a binder of type [t] is given to
     the template as: a [Read] the read view, a [Write] the
     writable view, where its mapped type declares one. *)
  let view_of use t =
    match mapped_head t with
    | None -> None
    | Some g -> (
      let p = Mapping_plan.find g in
      match use with
      | Read when Mapping_plan.has_view p Read_view -> Some (g, Mapping_plan.Read_view)
      | Write when Mapping_plan.has_view p Write_view -> Some (g, Mapping_plan.Write_view)
      | _ -> None )
  in
  (* The integer type of a value of type [t], where its mapped type's
     canonical type is written [Int t]. *)
  let integer_of t = Option.bind (mapped_head t) (fun g -> Mapping_plan.integer (Mapping_plan.find g)) in
  (* How a value of type [t] is read as a C++ integer, where its mapped type
     says ([MachineInteger]). *)
  let machine_integer_of t =
    Option.bind (mapped_head t) (fun g ->
        Option.map (fun text -> (g, text)) (Mapping_plan.find g).machine_integer )
  in
  let in_place use t =
    match mapped_head t with
    | Some _ when Option.has_some (view_of use t) -> false
    | Some g -> (
      let p = Mapping_plan.find g in
      match use with
      | Replace -> Mapping_plan.replace_form p = Mapping_plan.Physical_mutable_reference
      | Write | Write_canonical -> Mapping_plan.write_through p = Mapping_plan.Physical_mutable_reference
      | Ignore | Read | Read_canonical | Take | Opaque_use | Perform -> false )
    | _ -> false
  in
  let arguments =
    match specs with
    | Some specs ->
      (* Validated one to one when the mapping was resolved. *)
      List.map2
        (fun s ((b : Mapping_discovery.operation_binder), k, pos) ->
          { name = s.argument_name;
            use = s.argument_use;
            position = pos;
            binder = k;
            in_place = in_place s.argument_use b.binder_type;
            view = None;
            integer = integer_of b.binder_type;
            machine_integer = machine_integer_of b.binder_type })
        specs runtime
    | None ->
      List.map
        (fun ((b : Mapping_discovery.operation_binder), k, pos) ->
          let name = match b.binder_name with Name id -> Id.to_string id | Anonymous -> "" in
          {name; use = Opaque_use; position = pos; binder = k; in_place = false; view = None;
           integer = integer_of b.binder_type; machine_integer = machine_integer_of b.binder_type})
        runtime
  in
  let arg x =
    match List.find_opt (fun a -> a.name = x) arguments with
    | Some {use = Ignore; _} ->
      fail (Pp.strbrk (Printf.sprintf "operation_cpp names argument \"%s\", which is declared Ignore." x))
    | Some a -> a.position
    | None ->
      fail
        (Pp.strbrk
           (Printf.sprintf "operation_cpp names argument \"%s\", which is not a retained runtime binder of the operation." x))
  in
  let candidates =
    List.map (fun ((b : Mapping_discovery.operation_binder), _, _) -> (true, b.binder_type)) runtime
    @ [(false, binders.result_type)]
  in
  (* A call's type arguments are the type parameters alone: an operation's
     text names no dictionary, so a call passes none, as a value or as a
     type ({!Core_plan.Elaborate.classify}). *)
  let stored c = stored_parameter ~fail sigma binders candidates c in
  (* The position of the type parameter named [x] among a call's type
     arguments. *)
  let type_parameter x =
    match
      List.find_map
        (fun (b : Mapping_discovery.operation_binder) ->
          match (b.role, b.binder_name) with
          | Type_parameter m, Name id when Id.to_string id = x -> Some m
          | _ -> None)
        binders.binders
    with
    | Some m -> m
    | None ->
      fail
        (Pp.strbrk
           (Printf.sprintf "operation_cpp names TypeParameter \"%s\", which is not a type parameter of the operation." x))
  in
  let template t = compile_template ~fail ~arg ~stored t in
  (* A view's conversions, in the operation's vocabulary: the component
     types are the operation's type parameters ([%tN]) the type [t] stores
     them at. *)
  let conversions ~whole (g, kind) t =
    let p = Mapping_plan.find g in
    let at text =
      (* [text] is in the plan's vocabulary: [%tI] is the mapped type's type
         argument [I], stored at the operation's type parameter named by
         the component declared there. *)
      let component i = List.find_map (fun (c, j) -> if j = i then Some c else None) p.components in
      let n = String.length text in
      let b = Buffer.create n in
      let rec go i =
        if i >= n then ()
        else if text.[i] = '%' && i + 2 < n && text.[i + 1] = 't' && text.[i + 2] >= '0' && text.[i + 2] <= '9' then (
          let j = ref (i + 2) in
          while !j < n && text.[!j] >= '0' && text.[!j] <= '9' do incr j done;
          let k = int_of_string (String.sub text (i + 2) (!j - i - 2)) in
          ( match component k with
          | Some c ->
            Buffer.add_string b
              (Printf.sprintf "%%t%d" (stored_parameter ~fail sigma binders [(whole, t)] c))
          | None ->
            fail
              (Pp.strbrk
                 (Printf.sprintf
                    "a view conversion of the type of an argument names its type argument %d, which no component \
                     names, so Crane cannot name its C++ type at a call."
                    k)) );
          go !j )
        else (
          Buffer.add_char b text.[i];
          go (i + 1) )
      in
      go 0;
      Buffer.contents b
    in
    let texts (vs : Mapping_plan.views) =
      let v = Option.get (match kind with Mapping_plan.Read_view -> vs.read | Mapping_plan.Write_view -> vs.write) in
      { from_canonical = at v.from_canonical;
        read_from_write = (match kind with Mapping_plan.Write_view -> Option.map at vs.read_from_write | Mapping_plan.Read_view -> None);
        materialise = (match v.escape with Materialise e -> Some (at e) | Borrow_only -> None) }
    in
    (* A specialisation selected by the mapped type's type argument [i] is
       selected by the call's type argument its component is stored at. *)
    let call_position i =
      match List.find_map (fun (c, j) -> if j = i then Some c else None) p.components with
      | Some c -> stored_parameter ~fail sigma binders [(whole, t)] c
      | None ->
        fail (Pp.strbrk (Printf.sprintf "a specialisation of the type of an argument fixes its type argument %d, which no component names." i))
    in
    { kind;
      mapped = g;
      texts = texts p.views;
      specialised =
        List.map
          (fun (s : Mapping_plan.specialisation) ->
            (List.map (fun (i, e) -> (call_position i, e)) s.conditions, texts s.plan.views))
          p.specialisations }
  in
  let arguments =
    List.map
      (fun a ->
        match List.find_opt (fun ((b : Mapping_discovery.operation_binder), k, _) -> k = a.binder) runtime with
        | Some (b, _, _) ->
          {a with view = Option.map (fun gv -> conversions ~whole:true gv b.binder_type) (view_of a.use b.binder_type)}
        | None -> a)
      arguments
  in
  (* A result borrowed as a view, which a call materialises where it
     escapes. *)
  let result_view =
    match result with
    | Return_borrowed (((Read_view_borrow | Writable_view_borrow) as form), _) -> (
      let kind = match form with Writable_view_borrow -> Mapping_plan.Write_view | _ -> Mapping_plan.Read_view in
      let rec find t =
        match mapped_head t with
        | Some g -> Some (g, t)
        | None -> List.find_map find (snd (EConstr.decompose_app_list sigma t))
      in
      match find binders.result_type with
      | Some (g, t) when Mapping_plan.has_view (Mapping_plan.find g) kind -> Some (conversions ~whole:true (g, kind) t)
      | _ -> None )
    | _ -> None
  in
  let arg_type i = Option.bind (List.nth_opt arguments i) (fun a -> a.integer) in
  let plain = Mapping_validate.no_hole ~fail in
  let rec plan_type : Cpp.type_expr -> Mapping_plan.type_expr = function
    | Name s ->
      plain "the type" s;
      Name s
    | Apply (s, args) ->
      plain "the type" s;
      Apply
        ( s,
          List.map
            (function
              | Cpp.Type_arg t -> Mapping_plan.Type (plan_type t)
              | Cpp.Value_arg v ->
                plain "the type argument" v;
                Value v)
            args )
    | Stored_component c -> Parameter (stored c)
    | Pointer t -> Pointer (plan_type t)
    | Const t -> Const (plan_type t)
    | Unsafe_verbatim s ->
      plain "the type" s;
      Verbatim s
    | Int t -> Int t
    | Bool -> Name "bool"
    | Float64 -> Name "double"
    | Result_type -> fail (Pp.strbrk "operation_cpp names ResultType inside another type, which is not supported yet.")
    | Type_parameter x -> Parameter (type_parameter x)
    | Boxed_component _ -> fail (Pp.strbrk "operation_cpp names a BoxedComponent, which only a type's canonical type can.")
    | Source_type _ ->
      fail (Pp.strbrk "operation_cpp names a SourceType, which is not supported in an operation's body; use StoredComponent.")
  in
  let term_type : Cpp.type_expr -> Mapping_term.ty = function
    | Result_type -> Result
    | t -> Plan (plan_type t)
  in
  let body =
    match m.operation_cpp with
    | Structured body ->
      let result_type = integer_of binders.result_type in
      Structured
        (Mapping_term.fold ~fail ~arg_type
           (Mapping_term.resolve ~fail ~headers:m.operation_headers ~constructs:(Some (List.length arguments)) ~arg
              ~ty:term_type ~arg_type ~result_type body))
    | Statements body ->
      let result_type = integer_of binders.result_type in
      Statements
        (Mapping_term.fold_statements ~fail ~arg_type
           (Mapping_term.resolve_statements ~fail ~headers:m.operation_headers ~constructs:(Some (List.length arguments)) ~arg
              ~ty:term_type ~arg_type ~result_type ~yields_unit:(yields_unit sigma binders.result_type) body))
    | Expr e -> Text (template e)
    | With_body ("", b) -> Text (template b)
    | With_body (i, b) -> Text ("%result = " ^ template i ^ "; " ^ template b)
    | Unsupported why -> Unsupported why
  in
  (* An initialiser, compiled as the body is.  A call's arguments are
     evaluated once where the body names them more than once
     ({!Cpp_passes.Shared_args}): the initialiser, written in their place,
     may name each once. *)
  let resolve_initialiser t =
    let t =
      Mapping_term.fold ~fail ~arg_type
        (Mapping_term.resolve ~fail ~headers:m.operation_headers ~constructs:None ~arg ~ty:term_type ~arg_type
           ~result_type:None t)
    in
    List.iter
      (fun a ->
        if Mapping_term.splices t a.position > 1 then
          fail (Pp.strbrk (Printf.sprintf "an initialiser names argument \"%s\" more than once." a.name)))
      arguments;
    t
  in
  { instance = resolved.operation_instance;
    source = g;
    body;
    resolve_initialiser;
    arguments;
    binder_count = List.length binders.binders;
    call_slots =
      List.concat
        (List.mapi
           (fun k (b : Mapping_discovery.operation_binder) ->
             match b.role with
             | Runtime _ -> [Argument (List.find (fun a -> a.binder = k) arguments)]
             | Instance -> [Instance k]
             | Type_parameter _ | Erased -> [])
           binders.binders);
    result;
    result_view;
    facts;
    purity;
    headers = m.operation_headers }

let plans : t Core.Ref.Can.Map.t ref = State.cell State.Extraction Core.Ref.Can.Map.empty

let compiled () = Core.Ref.Can.Map.fold (fun _ p acc -> p :: acc) !plans []

let find g =
  match Core.Ref.Can.Map.find_opt g !plans with
  | Some p -> p
  | None ->
    (* Compiled at the canonical constant, which the environment holds: a
       reference the mapping is found by may carry a user name of its own
       ({!Core_passes.Functor_argument_members}). *)
    let p =
      compile (match g with Names.GlobRef.ConstRef c -> Names.GlobRef.ConstRef (Names.Constant.make1 (Names.Constant.canonical c)) | g -> g)
    in
    plans := Core.Ref.Can.Map.add g p !plans;
    p

let arity p = List.length p.arguments

(* The [T] of the constructor [g] of a family [E], which builds an [E T]:
   [None] unless it is a closed application of globals to types. *)
let event_conclusion env g = snd (Term.decompose_prod_decls (fst (Typeops.type_of_global_in_context env g)))

let event_yields_unit g =
  Mapping_plan.is_event_constructor g
  &&
  let env = Global.env () in
  yields_unit (Evd.from_env env) (EConstr.of_constr (event_conclusion env g))

let passes_through g =
  is_operation_head g
  &&
  match (find g).body with
  | Structured t -> List.mem (Mapping_term.text t) (List.init (arity (find g)) (Printf.sprintf "%%a%d"))
  | Statements _ | Text _ | Unsupported _ -> false

let event_result_type (type p) g : p Cpp_ir.Type.t option =
  let env = Global.env () in
  let rec type_ t : p Cpp_ir.Type.t option =
    let head, args = Constr.decompose_app_list t in
    let global =
      match Constr.kind head with
      | Constr.Ind (i, _) -> Some (GlobRef.IndRef i)
      | Const (c, _) -> Some (GlobRef.ConstRef c)
      | _ -> None
    in
    let args = List.map type_ args in
    match global with
    | Some g when List.for_all Option.has_some args -> Some (Entity_application (g, List.map Option.get args, []))
    | _ -> None
  in
  let conclusion = event_conclusion env g in
  if yields_unit (Evd.from_env env) (EConstr.of_constr conclusion) then None
  else match List.rev (snd (Constr.decompose_app_list conclusion)) with t :: _ -> type_ t | [] -> None

let event_statements : Mapping_term.stmt list option Core.Ref.Can.Map.t ref = State.cell State.Extraction Core.Ref.Can.Map.empty

(* An event's statements, whose arguments are its constructor's fields by
   number; the family's type parameter is not the operation's, so a type may
   only be closed or the result's. *)
let compile_event g k (body : Cpp.stmt list) =
  let env = Global.env () in
  let fail d =
    CErrors.user_err Pp.(hov 0 (str "Crane: the mapping of the event" ++ spc () ++ Printer.pr_global g ++ str ":" ++ spc () ++ d))
  in
  let fields = Inductiveops.constructor_nrealargs env k in
  let arg x =
    match int_of_string_opt x with
    | Some i when i >= 0 && i < fields -> i
    | _ -> fail (Pp.strbrk (Printf.sprintf "its statements name Arg \"%s\", which is not the number of a field of the constructor." x))
  in
  let rec closed : Cpp.type_expr -> Mapping_plan.type_expr = function
    | Name s -> Name s
    | Apply (s, args) ->
      Apply (s, List.map (function Cpp.Type_arg t -> Mapping_plan.Type (closed t) | Value_arg v -> Value v) args)
    | Pointer t -> Pointer (closed t)
    | Const t -> Const (closed t)
    | Unsafe_verbatim s -> Verbatim s
    | Int t -> Int t
    | Bool -> Name "bool"
    | Float64 -> Name "double"
    | Source_type _ | Stored_component _ | Result_type | Type_parameter _ | Boxed_component _ ->
      fail (Pp.strbrk "its statements name a type that is neither closed nor the ResultType.")
  in
  let ty : Cpp.type_expr -> Mapping_term.ty = function
    | Result_type when event_result_type g = None ->
      fail (Pp.strbrk "its statements name the ResultType of an event whose result is not of a closed type.")
    | Result_type -> Result
    | t -> Plan (closed t)
  in
  let sigma = Evd.from_env env in
  let result = EConstr.of_constr (snd (Term.decompose_prod_decls (fst (Typeops.type_of_global_in_context env g)))) in
  let arg_type _ = None in
  Mapping_term.fold_statements ~fail ~arg_type
    (Mapping_term.resolve_statements ~fail ~headers:(Mapping_plan.headers g) ~constructs:None ~arg ~ty ~arg_type
       ~result_type:None ~yields_unit:(yields_unit sigma result) body)

let statements g =
  if is_operation_head g then match (find g).body with Statements b -> Some b | Structured _ | Text _ | Unsupported _ -> None
  else
    match g with
    | GlobRef.ConstructRef k when Mapping_plan.is_event_constructor g -> (
      match Core.Ref.Can.Map.find_opt g !event_statements with
      | Some b -> b
      | None ->
        let b =
          match Mapping_plan.constructor_build k with
          | Statements b -> Some (compile_event g k b)
          | Template _ -> None
        in
        event_statements := Core.Ref.Can.Map.add g b !event_statements;
        b )
    | _ -> None

(* The first of [alternatives], those with most conditions first, all of
   whose conditions hold of [tys]. *)
let selected alternatives tys =
  List.find_map
    (fun (conditions, x) -> if List.for_all (fun (i, e) -> Mapping_plan.argument_is tys i e) conditions then Some x else None)
    (List.stable_sort (fun (a, _) (b, _) -> compare (List.length b) (List.length a)) alternatives)

let texts_at c tys = Option.default c.texts (selected c.specialised tys)

let initialiser p (initialisers : Mapping_plan.initialisers) =
  List.find_map (fun (r, t) -> if GlobRef.CanOrd.equal r p.source then Some (p.resolve_initialiser t) else None) initialisers

let local_initialiser p (plan : Mapping_plan.t) = Option.bind plan.local (fun l -> initialiser p l.constructions)

(* The construction stands for the [ConstructResult] node, which names
   every argument once (the count {!Cpp_passes.Shared_args} reads). *)
let construction p (plan : Mapping_plan.t) =
  let fail d =
    fail_operation p.source
      Pp.(str "the CanonicalConstructions of" ++ spc () ++ Printer.pr_global plan.head ++ str ", at the result's type," ++ spc () ++ d)
  in
  match initialiser p plan.constructions with
  | None ->
    fail
      (Pp.strbrk "declares no construction for the operation, whose body constructs its result (ConstructResult).")
  | Some t ->
    List.iter
      (fun a ->
        if Mapping_term.splices t a.position <> 1 then
          fail (Pp.strbrk (Printf.sprintf "constructs the result without naming argument \"%s\" exactly once." a.name)))
      p.arguments;
    t

let owns p a =
  match a.use with
  | Take | Opaque_use -> true
  | Ignore | Read | Read_canonical | Write | Write_canonical | Replace | Perform ->
    List.exists (function Retains_argument (x, _) -> x = a.name | _ -> false) p.facts

let stored p a =
  List.exists (function Writes_component (_, Some x) -> x = a.name | _ -> false) p.facts
  ||
  match p.result with
  | Return_fresh_identity inits -> List.exists (fun i -> i.initial_source_argument = Some a.name) inits
  | _ -> false

let slot_binder = function Argument a -> a.binder | Instance k -> k

let text p =
  match p.body with
  | Unsupported _ -> ""
  | Structured t -> Mapping_term.text t
  | Statements b -> Mapping_term.text_of_statements b
  | Text s -> s

let splices p =
  match p.body with
  | Unsupported _ -> Fun.const 0
  | Structured t -> Mapping_term.splices t
  | Statements b -> Mapping_term.statement_splices b
  | Text s ->
    let holes = Cpp_ir.Foreign_template.term_template s in
    fun i -> List.length (List.filter (function Cpp_ir.Foreign_template.Arg j -> j = i | _ -> false) holes)

let is_instance_slot p i = match List.nth_opt p.call_slots i with Some (Instance _) -> true | Some (Argument _) | None -> false

let owned_call_arguments p = List.map (function Argument a -> owns p a | Instance _ -> false) p.call_slots

let performed_arguments g =
  if is_operation_head g then
    List.filter_map (fun a -> if a.use = Perform then Some a.position else None) (find g).arguments
  else []

let headers g = if is_operation_head g then (find g).headers else []

let in_place_positions p = List.filter_map (fun a -> if a.in_place then Some a.position else None) p.arguments

let canonical_borrow_origin p =
  match p.result with
  | Return_borrowed (Canonical_borrow, origin) ->
    let rec index i = function
      | [] -> None
      | Argument a :: _ when a.name = origin.path_argument -> Some i
      | _ :: rest -> index (i + 1) rest
    in
    index 0 p.call_slots
  | _ -> None
