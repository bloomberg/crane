(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names
module X = Core.Expr

exception Decline

let require condition = if not condition then raise_notrace Decline
let same = GlobRef.CanOrd.equal
let same_type a b = Base.Core_util.eq_core_type (Base.Type_util.resolve_meta a) (Base.Type_util.resolve_meta b)

let native = function
  | GlobRef.ConstructRef (ip, _) as ctor ->
    let owner = GlobRef.IndRef ip in
    not (Base.Table.is_custom ctor || Base.Table.is_custom owner || Base.Table.is_coinductive owner)
  | _ -> false

let integer head =
  if Base.Mapping_plan.is_type_head head then Base.Mapping_plan.integer (Base.Mapping_plan.find head)
  else None

let scalar ty = match Base.Type_util.resolve_meta ty with
  | Core.Type.Global_app {head; type_arguments = []; _} -> Option.has_some (integer head)
  | _ -> false

(* Fusion interleaves the producer and consumer. Accept only structured
   operations whose integer expressions can be evaluated without effects or
   partial operations, such as division or signed arithmetic overflow. *)
let total_operation ref_ =
  let open Base.Mapping_operation in
  if not (is_operation_head ref_) then false
  else
    let op = find ref_ in
    let arg_type index = Option.bind (List.nth_opt op.arguments index) (fun a -> a.integer) in
    let rec total (e : Base.Mapping_term.t) =
      match e with
      | Arg i -> Option.has_some (arg_type i)
      | Lit _ -> true
      | Binop ((Add | Subtract | Multiply), a, b) ->
        total a && total b
        && (match Base.Mapping_term.type_of ~arg_type e with Some (U32 | U64 | Size) -> true | _ -> false)
      | _ -> false
    in
    op.purity = Pure && op.result = Return_value && op.facts = []
    && List.for_all (fun a -> a.use = Base.Mapping_descriptor.Read && not a.in_place && Option.is_empty a.view)
         op.arguments
    && match op.body with Structured body -> total body | _ -> false

let branch_fields (b : _ Core.Match.Branch.at) =
  match b.pattern with
  | Core.Pattern.Constructor {constructor; _}
    when native constructor && Core.Pattern.binds_all (List.length b.binders) b.pattern ->
    constructor
  | _ -> raise_notrace Decline

let unary_match defs use =
  match Core.Ref.User.Map.find_opt use.Core.Global_use.callee defs with
  | Some (Specialize.Fix fd) when Base.Core_util.type_maxvar fd.type_ = 0 ->
    (match Specialize.body_of defs use, fd.type_ with
     | Some (X.Lambda {parameter; parameter_type;
                       body = X.Match {scrutinee = X.Bound_variable {index = 1; _};
                                       scrutinee_type; branches; occurrence}}),
       Core.Type.Arrow {result; _} when same_type parameter_type scrutinee_type ->
       (parameter, parameter_type, result, branches, occurrence)
     | _ -> raise_notrace Decline)
  | _ -> raise_notrace Decline

let integer_literal e =
  let e = match e with X.Construct _ -> Numeral_literal.fold e | _ -> e in
  match e with
  | X.Numeral {inductive; _} when Option.has_some (integer inductive) -> Some e
  | _ -> None

type field = Scalar of int | Value of Core.Expr.extracted | Child of Core.Expr.extracted

let compose defs entity body type_ =
  let consumer, producer =
    match body with
    | X.Lambda {body = X.Apply {callee = X.Global consumer;
        arguments = [X.Apply {callee = X.Global producer; arguments = [X.Bound_variable {index = 1; _}]}]}; _} ->
      (consumer, producer)
    | _ -> raise_notrace Decline
  in
  (* The replacement has its own recursion, so require it to be eligible
     for the loop lowering used by the original workers. *)
  require (Base.Table.should_loopify entity && not (Base.Table.is_custom entity)
           && Base.Core_util.type_maxvar type_ = 0
           && not (same producer.callee consumer.callee));
  let parameter, input, intermediate, producers, occurrence = unary_match defs producer in
  let _, consumed, output, consumers, _ = unary_match defs consumer in
  require (same_type intermediate consumed && scalar output);
  require (match type_ with Core.Type.Arrow {parameter; result; _} ->
             same_type input parameter && same_type output result | _ -> false);
  require (Array.length producers <= 16 && Array.length consumers <= 16);
  let equations = Array.to_list (Array.map (fun b -> (branch_fields b, b)) consumers) in
  let recursive_calls = ref 0 in
  let compose_branch (b : _ Core.Match.Branch.at) =
    ignore (branch_fields b);
    let fields = Array.of_list (List.rev_map snd b.binders) in
    let input_field i ty =
      i > 0 && i <= Array.length fields && ty fields.(i - 1)
    in
    let rec payload = function
      | X.Bound_variable {index; _} -> input_field index scalar
      | X.Apply {callee = X.Global use; arguments} ->
        total_operation use.callee && List.for_all payload arguments
      | e -> Option.has_some (integer_literal e)
    in
    let generated ctor arguments =
      let consume =
        match List.find_opt (fun (r, _) -> same r ctor) equations with
        | Some (_, b) -> b
        | None -> raise_notrace Decline
      in
      require (List.compare_lengths arguments consume.binders = 0);
      let locals = ref [] and local_count = ref 0 in
      let slots =
        let slot arg ty =
          match arg with
          | X.Apply {callee = X.Global use; arguments = [X.Bound_variable {index; _} as child]}
            when same use.callee producer.callee && same_type ty intermediate
                 && input_field index (same_type input) -> Child child
          | X.Bound_variable {index; _} as arg when scalar ty && input_field index (same_type ty) ->
            Value arg
          | arg when scalar ty && payload arg ->
            let level = !local_count in
            incr local_count;
            let binder = Core.Binder_name.Generated (Id.of_string ("fused_payload_" ^ string_of_int level)) in
            locals := (binder, ty, Base.Core_util.ast_lift level arg) :: !locals;
            Scalar level
          | _ -> raise_notrace Decline
        in
        List.fold_left2 (fun slots arg (_, ty) -> slot arg ty :: slots)
          [] arguments consume.binders |> Array.of_list
      in
      (* A new scalar local must not need to survive a recursive call in
         this first version. Existing scalar binders can be saved normally. *)
      require (!local_count = 0 || Array.for_all (function Child _ -> false | _ -> true) slots);
      let uses = Array.make (Array.length slots) 0 in
      let take i =
        require (i > 0 && i <= Array.length slots);
        uses.(i - 1) <- uses.(i - 1) + 1;
        require (uses.(i - 1) = 1);
        slots.(i - 1)
      in
      let rec substitute = function
        | X.Apply {callee = X.Global use; arguments = [X.Bound_variable {index; _}]}
          when same use.callee consumer.callee ->
          (match take index with
           | Child arg ->
             incr recursive_calls;
             X.Apply {callee = X.Global (Base.Core_util.self_reference entity); arguments = [Base.Core_util.ast_lift !local_count arg]}
           | Scalar _ | Value _ -> raise_notrace Decline)
        | X.Bound_variable {index; _} ->
          (match take index with
           | Scalar level -> X.fresh_rel (!local_count - level)
           | Value arg -> Base.Core_util.ast_lift !local_count arg
           | Child _ -> raise_notrace Decline)
        | X.Apply {callee = X.Global use; arguments} when total_operation use.callee ->
          X.Apply {callee = X.Global use; arguments = List.map substitute arguments}
        | e -> (match integer_literal e with Some n -> n | None -> raise_notrace Decline)
      in
      let answer = substitute consume.body in
      (* Even an unused recursive result is evaluated by the strict
         producer. The first version preserves every recursive visit. *)
      Array.iteri (fun i -> function Child _ -> require (uses.(i) = 1) | Scalar _ | Value _ -> ()) slots;
      (* Bind the producer's scalar payloads at their stored types, so
         fusion preserves integer conversions even at promoted operands. *)
      List.fold_left (fun body (binder, binder_type, value) ->
        X.Let {binder; binder_type; value; body;
               occurrence = Core.Occurrence.fresh ()}) answer !locals
    in
    match b.body with
    | X.Construct {constructor; arguments; result_type; _} when native constructor && same_type intermediate result_type ->
      require (Base.Core_util.ast_size b.body <= 64);
      {b with body = generated constructor arguments; result_type = output}
    | _ -> raise_notrace Decline
  in
  List.iter (fun (_, (b : _ Core.Match.Branch.at)) ->
    require (Base.Core_util.ast_size b.body <= 64)) equations;
  let branches = Array.map compose_branch producers in
  require (!recursive_calls > 0);
  let body = X.Lambda {parameter; parameter_type = input;
    body = X.Match {scrutinee = X.fresh_rel 1; scrutinee_type = input; branches; occurrence}} in
  require (Base.Core_util.ast_size body <= 256);
  Core.Decl.Recursive_group (Core.Nonempty.singleton {Core.Recursion.Definition.entity; body; type_})

let structure program =
  let defs = Specialize.definitions program in
  Modutil.map_struct_decls (function
    | Core.Decl.Value {entity; body; type_} as original ->
      (try compose defs entity body type_ with Decline -> original)
    | d -> d) program
