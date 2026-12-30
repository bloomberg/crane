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

(* Fuse two complete scalar folds on the same input. Each matched child
   contributes one pair, destructured before combining the two answers. *)
let pair_folds defs entity body type_ =
  require (Base.Table.should_loopify entity && not (Base.Table.is_custom entity)
           && Base.Core_util.type_maxvar type_ = 0);
  let left, right, pair, output =
    match body with
    | X.Lambda {body = X.Construct {constructor; result_type; arguments =
        [X.Apply {callee = X.Global left; arguments = [X.Bound_variable {index = 1; _}]};
         X.Apply {callee = X.Global right; arguments = [X.Bound_variable {index = 1; _}]}]; _}; _}
      when native constructor -> (left, right, constructor, result_type)
    | _ -> raise_notrace Decline
  in
  (* Restrict the returned aggregate to a single-constructor type so the
     recursive answers can be destructured with an exhaustive match. *)
  require (match pair with GlobRef.ConstructRef ((kn, i), 1) ->
    Base.Table.get_ind_nb_ctors_opt kn i = Some 1 | _ -> false);
  let parameter, input, left_ty, left_branches, occurrence = unary_match defs left in
  let _, right_input, right_ty, right_branches, _ = unary_match defs right in
  require (same_type input right_input && scalar left_ty && scalar right_ty
           && Array.length left_branches = Array.length right_branches
           && Array.length left_branches <= 16);
  require (match type_ with Core.Type.Arrow {parameter; result; _} ->
    same_type parameter input && same_type result output | _ -> false);
  let equations = Array.to_list (Array.map (fun b -> (branch_fields b, b)) right_branches) in
  let recursive = ref false in
  let combine (b : _ Core.Match.Branch.at) =
    let ctor = branch_fields b in
    let other =
      match List.find_opt (fun (r, _) -> same r ctor) equations with
      | Some (_, other) -> other
      | None -> raise_notrace Decline
    in
    require (List.compare_lengths b.binders other.binders = 0
             && List.for_all2 (fun (_, a) (_, b) -> same_type a b) b.binders other.binders
             && Base.Core_util.ast_size b.body <= 64 && Base.Core_util.ast_size other.body <= 64);
    let count = List.length b.binders in
    let types = Array.of_list (List.rev_map snd b.binders) in
    let children = List.filter (fun i -> same_type input types.(i - 1)) (List.init count (fun i -> i + 1)) in
    let n = List.length children in
    if n > 0 then recursive := true;
    let substitute fold side term =
      let used = Array.make count false in
      let rec go = function
        | X.Apply {callee = X.Global use; arguments = [X.Bound_variable {index; _}]}
          when same use.callee fold.Core.Global_use.callee ->
          require (index > 0 && index <= count && same_type input types.(index - 1) && not used.(index - 1));
          used.(index - 1) <- true;
          let slot, _ = List.find (fun (_, child) -> child = index) (List.mapi (fun j x -> (j, x)) children) in
          X.fresh_rel (2 * (n - slot) - side)
        | X.Bound_variable {index; _} ->
          require (index > 0 && index <= count && scalar types.(index - 1));
          X.fresh_rel (index + 2 * n)
        | X.Apply {callee = X.Global use; arguments} when total_operation use.callee ->
          X.Apply {callee = X.Global use; arguments = List.map go arguments}
        | e -> (match integer_literal e with Some n -> n | None -> raise_notrace Decline)
      in
      let result = go term in
      List.iter (fun i -> require used.(i - 1)) children;
      result
    in
    let left_result = substitute left 0 b.body in
    let right_result = substitute right 1 other.body in
    let answer = X.Construct {constructor = pair; arguments = [left_result; right_result];
                              result_type = output; occurrence = Core.Occurrence.fresh ()} in
    let body = List.fold_right (fun (j, child) body ->
      let scrutinee = X.Apply {callee = X.Global (Base.Core_util.self_reference entity);
                               arguments = [X.fresh_rel (child + 2 * j)]} in
      let name side = Core.Binder_name.Generated (Id.of_string ("fold_" ^ side ^ "_" ^ string_of_int j)) in
      let branch = {Core.Match.Branch.binders = [name "left", left_ty; name "right", right_ty];
                    pattern = Core.Pattern.Constructor {constructor = pair;
                      fields = [Core.Pattern.Bound_variable 2; Core.Pattern.Bound_variable 1]};
                    result_type = output; body} in
      X.Match {scrutinee; scrutinee_type = output; branches = [|branch|];
               occurrence = Core.Occurrence.fresh ()})
      (List.mapi (fun j child -> (j, child)) children) answer in
    {b with body; result_type = output}
  in
  let branches = Array.map combine left_branches in
  require !recursive;
  let body = X.Lambda {parameter; parameter_type = input;
    body = X.Match {scrutinee = X.fresh_rel 1; scrutinee_type = input; branches; occurrence}} in
  require (Base.Core_util.ast_size body <= 256);
  Core.Decl.Recursive_group (Core.Nonempty.singleton {Core.Recursion.Definition.entity; body; type_})

(* A closed consumer may observe just the constructor tag. Keep the
   producer's decisions and bypass construction when all payload work is
   total, and the selected answer is independent of the bound fields. *)
let compose_tag defs entity body type_ =
  let consumer, producer =
    match body with
    | X.Lambda {body = X.Apply {callee = X.Global consumer;
        arguments = [X.Apply {callee = X.Global producer;
                      arguments = [X.Bound_variable {index = 1; _}]}]}; _} ->
      (consumer, producer)
    | _ -> raise_notrace Decline
  in
  require (not (Base.Table.is_custom entity) && Base.Core_util.type_maxvar type_ = 0);
  let unary_term (use : Core.Global_use.extracted) =
    match Core.Ref.User.Map.find_opt use.callee defs, Specialize.body_of defs use with
    | Some (Specialize.Term (_, ty)), Some (X.Lambda {parameter; parameter_type; body})
      when Base.Core_util.type_maxvar ty = 0 -> (parameter, parameter_type, body)
    | _ -> raise_notrace Decline
  in
  let parameter, input, producer_body = unary_term producer in
  let _, intermediate, consumer_body = unary_term consumer in
  let output =
    match type_ with
    | Core.Type.Arrow {parameter; result; _} when same_type parameter input && scalar result -> result
    | _ -> raise_notrace Decline
  in
  let cases =
    match consumer_body with
    | X.Match {scrutinee = X.Bound_variable {index = 1; _};
               scrutinee_type; branches; _} when same_type scrutinee_type intermediate ->
      Array.to_list (Array.map (fun (b : _ Core.Match.Branch.at) ->
        let ctor = branch_fields b in
        require (same_type b.result_type output);
        match integer_literal b.body with Some answer -> (ctor, answer) | None -> raise_notrace Decline) branches)
    | _ -> raise_notrace Decline
  in
  let rec payload types = function
    | X.Bound_variable {index; _} ->
      index > 0 && (match List.nth_opt types (index - 1) with Some ty -> scalar ty | None -> false)
    | X.Apply {callee = X.Global use; arguments} ->
      total_operation use.callee && List.for_all (payload types) arguments
    | e -> Option.has_some (integer_literal e)
  in
  let rec rewrite types = function
    | X.Construct {constructor; result_type; arguments; _}
      when native constructor && same_type result_type intermediate
           && List.for_all (payload types) arguments ->
      (match List.find_opt (fun (r, _) -> same constructor r) cases with
       | Some (_, answer) -> answer
       | None -> raise_notrace Decline)
    | X.Match m ->
      X.Match {m with branches = Array.map (fun (b : _ Core.Match.Branch.at) ->
        {b with result_type = output; body = rewrite (List.rev_map snd b.binders @ types) b.body})
        m.branches}
    | _ -> raise_notrace Decline
  in
  require (Base.Core_util.ast_size producer_body <= 128);
  let body = X.Lambda {parameter; parameter_type = input; body = rewrite [input] producer_body} in
  Core.Decl.Value {entity; body; type_}

let structure program =
  let defs = Specialize.definitions program in
  Modutil.map_struct_decls (function
    | Core.Decl.Value {entity; body; type_} as original ->
      (try compose defs entity body type_ with Decline ->
       try pair_folds defs entity body type_ with Decline ->
       try compose_tag defs entity body type_ with Decline -> original)
    | d -> d) program
