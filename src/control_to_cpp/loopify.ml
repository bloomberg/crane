(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** {1 Loopify Pass: Recursive-to-Iterative Transformation}

    Transforms recursive C++ functions and methods ({!Cpp_ir.Lowered}) into iterative equivalents
    using while loops and explicit stacks. This eliminates C++ stack recursion,
    enabling safe execution of deeply recursive algorithms extracted from Coq.
    It runs on CppIR between translation and the finish pipeline: ControlIR
    lowering ({!Lower}) calls the exported transforms directly.

    {2 Motivation}

    Coq programs often use deep recursion (e.g., structural recursion on large
    trees or lists). Direct translation to C++ would cause stack overflow on
    large inputs. The loopify pass converts recursion into iteration, using:
    - Shadow variables for tail recursion
    - Explicit [std::vector] stacks for non-tail recursion
    - Typed frame structs with [std::variant] dispatching

    {2 Supported Recursion Patterns}

    {3 Tail Recursion}
    [f x = if base(x) then result else f(next(x))]

    Converted to [while] loop with mutable shadow variables. No stack needed
    since no work happens after the recursive call.

    {3 Tail Modulo Cons}
    [map f l = match l with [] -> [] | x :: xs -> f x :: map f xs]

    Converted to a loop that builds each constructor cell before the
    recursive call fills its hole ({!Tmc}).

    {3 Non-Tail Recursion (Single Call)}
    [f x = if base(x) then result else combine(x, f(next(x)))]

    Uses an explicit stack with [_call] and [_after_f] frames.  The
    [_call] frame initiates a computation; a [_after_f] frame saves
    what runs after the call returns.

    {3 Multi-Recursion (2+ Calls per Branch)}
    [fib n = if n < 2 then 1 else fib(n-1) + fib(n-2)]

    Uses chained [_after_f] frames, one per point a call returns to, for
    several recursive calls in the same expression.

    {2 Architecture}

    The pass operates in several stages:

    {ol
    {- {b Strategy}: the recursion plan decides, from each function's Core
       body before any is lowered, whether it is a tail loop, a loop tail
       modulo cons, a machine with a stack of frames, suspended, or not
       looped at all ({!planned_strategy}, {!Core_plan.Recursion.strategy}).}
    {- {b Transformation}: the strategy picks the rewrite:
       {!transform_tail} for a [while] loop with shadow variables,
       {!transform_tmc} for tail modulo cons, {!transform_nontail} for a
       frame-based stack.}
    {- {b Normalized input}: {!Core_plan.Normalize} binds every non-tail recursive
       call in evaluation order before translation, so the transforms meet
       each one as a statement; tail modulo cons reads the body with those
       bindings put back ({!Cpp_passes.Temporaries.own_stmts}).}
    {- {b Frame generation}: typed frame structs ([_call],
       [_after_f]) and a dispatch loop that tests the popped frame with
       [std::holds_alternative] in an if/else-if chain.}
    {- {b Postcondition}: {!classify} runs again on the finished body; a
       surviving self-call turns the outcome into a decline
       ({!report_outcome}).}}

    {2 Decltype Rewriting}

    A frame saves locals.  A frame struct field whose local's type is unknown
    falls back to [std::decay_t<decltype(x)>]; the local is not in scope where
    the struct is defined, so {!Frame.decltype_of_saved_local} reads it
    as [std::declval<T&>()] where the type environment knows [T].

    {2 Adopted Bodies}

    Some of a function's recursion lives in a lambda: a fixpoint local to it
    (Coq's [let fix], or a [fix] applied in argument position).  Such a body
    is not loopified on its own: two machines cannot share
    a stack, so each would unwind through the other and the C++ would still
    recurse.  Instead it is {e adopted} as a second entry point of the
    enclosing machine -- its own [_call_<name>] frame carrying its parameters
    and the variables it captures, dispatched from the same loop over the same
    [std::variant] stack.  See {!Frame.adopted} for how the two
    shapes are made alike, {!Frame.find_in_flow} for which
    statements are searched, and {!Frame.machine_entry} for what an
    entry is.

    {2 Modules}

    The pass is split by responsibility: {!Analysis} finds and
    classifies recursive calls, {!Tail}, {!Tmc} and
    {!Frame} are the rewrite strategies, and this module dispatches
    between them.  A mutual-recursion partner is spliced into a function's
    Core body before any of this ({!Core_plan.Recursion.splice_partners}).  What
    it lowers, and where,
    is the recursion plan's, read off the ControlIR of each loop as the
    definition is generated ({!Lower}).

    @since Crane 1.0 *)

open Names
open Cpp_ir.Type
open Cpp_ir.Stmt
open Cpp_ir.Expr

include Analysis
include Tail
include Tmc
include Frame

(** {2 Main transformation dispatch} *)

(** Why a loop with no ControlIR is not lowered. *)
let no_control_ir = "the loop has no ControlIR"

(** [check], narrowed to the calls the tail loop of [loop] jumps at, as its
    ControlIR has them ({!Core_to_control.Lower_control.loop}): a call made of one of its
    Continues.  [check] still reads the call's arguments and receiver.  A
    loop with no ControlIR is a violation, and the transform declines. *)
let planned_jumps ~unit loop check =
  match Option.bind loop (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) with
  | None ->
    Base.Probe.violation "control IR" (Pp.str no_control_ir);
    raise (Not_linearisable no_control_ir)
  | Some t ->
    let continues = Control_ir.Term.continues t in
    fun e ->
      match made_of e with
      | Some o when List.exists (Core.Occurrence.equal o) continues -> check e
      | Some _ | None -> None

(** [transform jumped], the loop [loop] the transform makes, telling
    [jumped] each call it rewrites into a jump, or, tail modulo cons, builds
    a branch's cells around.  Under [CRANE_CHECK_IR] those calls must be the
    [Continue]s and [Continue_into]s of the loop's ControlIR
    ({!Core_to_control.Lower_control.loop}), which every such loop has. *)
let checked_tail_loop ~unit loop transform =
  let jumps = ref [] in
  let body = transform (fun e -> jumps := made_of e :: !jumps) in
  ( match loop with
  | Some l when Base.Probe.checking () -> (
    let what () =
      match l with
      | Control_ir.Loop.Function r -> Pp.str (Base.Table.kername_of_global r)
      | Control_ir.Loop.Member _ -> Pp.str "a local fixpoint"
    in
    match (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) l with
    | None -> Base.Probe.violation "control IR" Pp.(str "no ControlIR for the loop of " ++ what ())
    | Some t when not (made_as_planned (Control_ir.Term.continues t) (List.rev !jumps)) ->
      Base.Probe.violation "control IR"
        Pp.(str "the calls the loop of " ++ what () ++ str " jumps at are not its Continues")
    | Some _ -> () )
  | Some _ | None -> () );
  body

(** Whether the local fixpoint [member] is used in its own body as no turn
    of its loop: named as a value, applied to fewer arguments than it takes,
    or called in a closure its body builds.  What such a use names is the
    function, which a loop does not leave in scope of its own body, so the
    fixpoint stays the Y-combinator it is generated as. *)
let member_escapes ~unit ((occurrence, index) as member) =
  let plan = Unit_plan.Context.recursion unit in
  Core_plan.Recursion.named_as_value plan member
  ||
  match Core_to_control.Lower_control.loop (Unit_plan.Context.control unit) (Control_ir.Loop.Member (occurrence, index)) with
  | None -> false
  | Some t ->
    let turns = Control_ir.Term.continues t in
    List.exists
      (fun o -> not (List.exists (Core.Occurrence.equal o) turns))
      (Core_plan.Recursion.member_calls plan member)

(** How the calls the machine of the loop [l] is entered by, [entries],
    each with whether it resumes after it, disagree with its ControlIR, if
    they do ({!Core_to_control.Lower_control.loop}): they must be its [Continue]s, and,
    where it builds nothing tail modulo cons, those resumed after the
    [Continue]s in a [Resume]'s value.  A call is entered from every branch
    a continuation is merged into, so they are compared as sets. *)
let machine_disagreement ~unit l entries =
  let what () =
    match l with
    | Control_ir.Loop.Function r -> Pp.str (Base.Table.kername_of_global r)
    | Control_ir.Loop.Member _ -> Pp.str "a local fixpoint"
  in
  let within a b = List.for_all (fun o -> List.exists (Core.Occurrence.equal o) b) a in
  let same a b = within a b && within b a in
  let made resumed = List.filter_map (fun (r, o) -> if resumed r then o else None) entries in
  match (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) l with
  | None -> Some Pp.(str "no ControlIR for the machine of " ++ what ())
  | Some _ when List.exists (fun (_, o) -> not (Option.has_some o)) entries ->
    Some Pp.(str "the machine of " ++ what () ++ str " is entered by a call made of no Core call")
  | Some t ->
    if not (same (made (fun _ -> true)) (Control_ir.Term.continues t)) then
      Some Pp.(str "the calls the machine of " ++ what () ++ str " is entered by are not its Continues")
    else if Control_ir.Term.continues_into t = [] && not (same (made Fun.id) (Control_ir.Term.resumed t)) then
      Some Pp.(str "the calls the machine of " ++ what () ++ str " resumes after are not its Resumes' Continues")
    else None

(** The loop counting the pending continuations of a recursion whose frames
    would save nothing ({!Pending}), [tail] making the tail loop of a body
    with its calls made tail calls; [None] where the recursion is not of the
    shape, or the tail loop cannot be made. *)
let counted_loop ~unit ~loop tail check ret_ty body =
  try
    Pending.loop check ret_ty body ~tail:(fun counted ->
        checked_tail_loop ~unit loop (fun jumped -> tail ~jumped counted) )
  with Not_linearisable _ -> None

(** [transform entered], the machine with a stack of [loop] the frame
    transform makes, telling [entered] each call it enters the machine by and
    whether it resumes after it, with those calls; [None] where it enters it
    by none, and the machine, which would run its body once, is not made.  A
    recursion it does not take is then left where it was.  The calls must
    agree with the loop's ControlIR ({!machine_disagreement}), whatever
    calls the machine leaves, which are ordinary recursive calls there: a
    machine disagreeing is a violation under [CRANE_CHECK_IR], and is not
    made. *)
let checked_frame_machine ~unit loop transform =
  let entries = ref [] in
  let body = transform (fun ~resumes e -> entries := (resumes, made_of e) :: !entries) in
  if !entries = [] then None
  else
    match Option.bind loop (fun l -> machine_disagreement ~unit l !entries) with
    | Some why ->
      Base.Probe.violation "control IR" why;
      None
    | None -> Some (body, !entries)

(** The strategy of the local fixpoint [fixpoint] as planned for the Core
    fixpoint it lowers ({!Core_plan.Recursion.strategy_at}).  A body with no
    fixpoint recorded on it, or one the plan does not know, a violation, is
    not loopified. *)
let planned_local_strategy ~unit (fixpoint : local_fixpoint option) =
  match fixpoint with
  | Some {member; binder; _} -> (
    let what () = Pp.(str "the local fixpoint " ++ Id.print binder) in
    let pointer_fields = constructor_pointer_fields unit in
    match Core_plan.Recursion.strategy_at (Unit_plan.Context.recursion unit) ~pointer_fields member with
    | Some planned -> planned
    | None ->
      Base.Probe.violation "recursion plan" Pp.(str "the recursion plan does not know " ++ what ());
      Core_plan.Recursion.No_loop )
  | None ->
    Base.Probe.violation "recursion plan"
      (Pp.str "a local fixpoint's body was reached with no Core fixpoint recorded on it");
    No_loop

(** The calls the machine of the function [r] is entered by, as the
    recursion plan names what a point resumes after: its own. *)
let entered_by_function r (c : Core_plan.Recursion.call) =
  match c.target with
  | Function g -> Base.Common.globref_equal g r
  | Member _ | Entering _ -> false

(** The calls the machine of the function [member] of a local fixpoint is
    entered by: that member's. *)
let entered_by_member (occurrence, member) (c : Core_plan.Recursion.call) =
  match c.target with
  | Member (o, m) -> Core.Occurrence.equal o occurrence && Int.equal m member
  | Function _ | Entering _ -> false

(** The calls the machine of the definition [r] is entered by: a
    function's own, or those of the member of the local fixpoint a helper
    lifted out for it lowers. *)
let entered_by_definition r =
  match Base.Lifted.of_ref r with
  | Some h -> Option.map entered_by_member (Base.Lifted.fixpoint h)
  | None -> Some (entered_by_function r)

(** The recursive calls of the definition [r], each by the occurrence the
    C++ call made of it records: a function's own, in its recursive group's
    bodies ({!Core_plan.Recursion.calls}), or those of the member of the local
    fixpoint a helper lifted for it lowers.  A call of one of them left in
    its finished body is one it still recurses by. *)
let definition_calls ~unit r =
  match Base.Lifted.of_ref r with
  | Some h -> Option.cata (Core_plan.Recursion.member_calls (Unit_plan.Context.recursion unit)) [] (Base.Lifted.fixpoint h)
  | None -> (Core_plan.Recursion.calls (Unit_plan.Context.recursion unit)) r

(** The calls a finished body of the function [f] still recurses by
    ({!definition_calls}), whatever C++ heads them. *)
let survivors ~unit (f : func) =
  calls_checker (List.concat_map (fun (r, _) -> definition_calls ~unit r) (Cpp_ir.Function.path_entries f.path))

(** The functions of the recursive group of the function [f], a lifted
    helper's none: what its finished body may not name as a value
    ({!Analysis.names_as_value}). *)
let group_of ~unit (f : func) =
  match Cpp_ir.Function.path_entries f.path with
  | [(r, _)] when Option.is_empty (Base.Lifted.of_ref r) ->
    Option.cata
      (fun (g : Core_plan.Recursion.group) -> g.members)
      [r]
      (Core_plan.Recursion.group_of (Unit_plan.Context.recursion unit) r)
  | _ -> []

(** {!survivors} of the method [mf]. *)
let method_survivors ~unit (mf : meth) = calls_checker (Option.cata (definition_calls ~unit) [] mf.globref)

(** {2 Inner lambda loopification}

    Transforms the local fixpoints within function bodies into iterative
    versions using the same while-loop or stack-frame techniques as
    top-level functions. *)

(* The positions of the parameters of the loop [l] its lambda takes, those
   that are not void, last first: the order Loopify keeps a local
   fixpoint's parameters in, the reverse of the lambda's own. *)
let kept_positions (l : Control_ir.Term.loop) =
  List.filteri (fun _ (_, ty) -> not (Base.Type_util.unwritten_binder ty)) (List.mapi (fun i (_, ty) -> (i, ty)) l.parameters)
  |> List.rev_map fst

(** Why a local fixpoint whose ControlIR says nothing of the parameters its
    loop varies is not lowered. *)
let no_varying_plan = "no ControlIR loop says which parameters vary"

type member_plan = {
  member_varying : bool list;
  member_parts : bool list;
  member_moves : (Core.Occurrence.t * Ownership_ir.Region.Continue_move.t list) list;
}

let member_plan ~unit ~frames ~modes member params =
  match (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) (Control_ir.Loop.Member (fst member, snd member)) with
  | Some (Loop l) ->
    let kept = kept_positions l in
    if List.compare_lengths kept params <> 0 then None
    else
      let invariant = Control_ir.Term.invariant_parameters l in
      let in_place = Core_plan.Recursion.in_place in
      let parts =
        Control_ir.Term.parts_passed ~pointer_fields:(constructor_pointer_fields unit) ~copied:constructor_copies_field
          ~cell_fields:(constructor_cell_fields unit) ~in_place l
      in
      let parts =
        if not frames then parts
        else
          (* As the fixpoint's plan passes the parameter. *)
          let holdable : Frame_storage.parameter -> bool = function
            | Own i ->
              let planned = Frame_storage.local_holdable unit l i = Some true in
              Frame_storage.check_local i ~planned ~declared:(fun () ->
                  List.exists2
                    (fun k ((_, ty), mode) -> k = i && Option.has_some (borrowed_value_param_pointee unit mode ty))
                    kept (List.combine params modes) );
              planned
            | Entered _ -> false
          in
          List.map2
            (fun part (storage : Ownership_ir.Region.Storage.t) -> part || storage = Local)
            parts
            (Frame_storage.plan ~cell_fields:(constructor_cell_fields unit) ~in_place ~holdable l).own
      in
      Some
        { member_varying = List.map (fun i -> not (List.nth invariant i)) kept;
          member_parts = List.map (List.nth parts) kept;
          member_moves =
            ( if frames then []
              else
                List.map (fun (o, flags) -> (o, List.map (List.nth flags) kept))
                  (Ownership_ir.Region.continue_moves ~effects:(Unit_plan.Context.loop_effects unit) l) ) }
  | Some _ | None -> None

(** Walk through a statement list and loopify each local fixpoint: the
    implementation lambda of the Y-combinator pair a local [fix] becomes
    ({!Core_to_cpp.Local_functions.gen_local_fix_by_ref}), which recurses through its
    self-parameter, as the program's recursion plan has it
    ({!planned_local_strategy}).  A [let]-bound lambda cannot name the
    variable it is bound to, so no other lambda recurses.

    Descends into all nested statement structures (if/else, while loops,
    match branches, switch, blocks) and into lambda expressions within
    assignments and returns, to find local fixpoints at any depth.

    @param tail_only  Lower tail loops only, leaving any other local
                      fixpoint as it is
    @param tparams    Type parameters of the enclosing function
    @param outer_env  The parameters of the enclosing function, which a
                      local fixpoint captures; what else is in scope where it
                      is bound is added on the way there
    @param body       The statement list to scan and transform
    @return The statement list with all recursive local fixpoints loopified *)
let loopify_inner_lambdas ~unit ?(tail_only = false) ~tparams ?(outer_env = []) body =
  (* [env] with a lambda's parameters. *)
  let lambda_env env (l : lambda) =
    List.filter_map (fun (ty, id) -> Option.map (fun id -> (id, ty)) id) l.params @ env
  in
  (* Y-combinator idiom emitted by {!Core_to_cpp.Local_functions.gen_local_fix_by_ref} for
     local fixpoints:
     {v
       auto f_impl = [&](auto& _self_f, A... args) { ... _self_f(_self_f, newargs) ... };
       auto f      = [&](A... args) { return f_impl(f_impl, args); };
     v}
     The lambda's FIRST parameter is a single self-reference [_self_f] and
     the recursive call forwards it as its own first argument.  Recognise it by
     the self-parameter its encoding recorded ({!fixpoint_self}), not by
     name, and lower it as the recursion plan has the member: a tail loop
     through {!transform_tail}, otherwise a machine through
     {!transform_nontail}, with a checker taking the calls the recursion
     plan finds of the member ({!planned_self_checker}), dropping the
     self-forward argument so the remaining args, the last first, align
     positionally with the non-self loop params, kept the last first too
     ([lparams] here is the lambda's parameters, in source order).  After transformation the self-parameter
     is unreferenced; the {!Emit.Print} lambda printer emits unreferenced
     params without a name, so there is no [-Wunused-parameter].  Only single
     (non-mutual) fixpoints are handled; a mutual group's lambda (one
     self-parameter per member) is left unchanged, and so is every non-tail
     one when [tail_only]. *)
  let try_loopify_ycomb ~outer_env ~fixpoint ~binders ~modes lparams ret_ty_opt lbody =
    match (fixpoint, fixpoint_self fixpoint lparams) with
    | None, _ | _, None -> None
    | Some {name; member; _}, Some self_id -> (
      let check = planned_self_checker ~unit member in
      let lbody = expose_tail_calls check lbody in
      match planned_local_strategy ~unit fixpoint with
      | No_loop -> None
      (* A local cofixpoint: its calls run when a thunk is forced, after it
         has returned, as a top-level one's do. *)
      | Suspended _ -> None
      | (Modulo_cons _ | Frame_stack) when tail_only -> None
      | (Tail_loop | Modulo_cons _ | Frame_stack) when member_escapes ~unit member ->
        record_outcome (Id.to_string name) (Declined survived_generically);
        None
      | (Tail_loop | Modulo_cons _ | Frame_stack) as strategy ->
        (* Loop params = all params except the self-param, the first as
           written; the last first. *)
        let loop_lparams =
          match lparams with _ :: rest -> List.rev rest | [] -> []
        in
        let params =
          List.filter_map
            (fun (ty, id_opt) ->
              match id_opt with Some pid -> Some (pid, ty) | None -> None )
            loop_lparams
        in
        let ret_ty = match ret_ty_opt with Some ty -> ty | None -> Void in
        (* The frame structs a non-tail transform emits are named after the
           fixpoint. *)
        let name = Id.to_string name in
        let modes = param_modes ~what:("the local fixpoint " ^ name) modes params in
        let frames = match strategy with Modulo_cons _ | Frame_stack -> true | _ -> false in
        match member_plan ~unit ~frames ~modes member params with
        | None ->
          record_outcome name (Declined no_varying_plan);
          None
        | Some {member_varying = varying; member_parts = parts; member_moves = moves} ->
        match
          match strategy with
          | Tail_loop ->
            report_outcome ~name ~check ~strategy:Tail
              (let loop = Some (Control_ir.Loop.Member (fst member, snd member)) in
               checked_tail_loop ~unit loop (fun jumped ->
                   transform_tail ~unit ~jumped ~moves ~varying ~parts ~modes tparams (planned_jumps ~unit loop check)
                     params ret_ty lbody ) )
          (* The tail-modulo-cons loop is built for a function, not a lambda:
             a local fixpoint gets it only through a helper lifted out of it. *)
          | Modulo_cons _ | Frame_stack ->
            report_outcome ~name ~check ~strategy:Frame
              (transform_nontail ~unit ~fn_name:name
                ~loop:(Control_ir.Loop.Member (fst member, snd member)) ~varying ~outer_env
                 ~binders ~entered_by:(entered_by_member member) ~parts ~modes check tparams
                 params ret_ty lbody)
          | No_loop | Suspended _ ->
            CErrors.anomaly (Pp.str "loopify: no loop cannot appear here")
        with
        (* A transform declining declines this fixpoint, which is left as it
           was, not the function it is in. *)
        | exception Not_linearisable why ->
          record_outcome name (Declined why);
          None
        (* A call the transform left -- one in a closure, say a fixpoint in
           the body that calls back, which a local machine does not adopt --
           recurses through the self-parameter the loop drops, so the
           fixpoint is left as it was: the decline {!report_outcome}
           recorded.  Params the loop body no longer mentions keep their
           names here; the lambda printer drops the name of any param its
           body does not reference, so unused ones do not trip
           [-Wunused-parameter]. *)
        | body' -> if classify check body' = No_recursion then Some (lparams, body') else None )
  in
  (* [env] types what is in scope at the statement, which a local fixpoint
     bound there captures. *)
  let rec process_stmts env stmts =
    match stmts with
    | [] -> []
    (* A Y-combinator local fixpoint from {!gen_local_fix_by_ref}:
       [Bind_variable(id, Declare Auto, Lambda(...))] whose first param is
       the single self-reference its encoding recorded. *)
    | (Bind_variable
        ( id,
          (Declare_deduced _ as tgt),
          Lambda
            ({ params = lparams;
              return_type = ret_ty_opt;
              body = lbody;
              capture = cap;
              fixpoint = fixpoint;
              binders = binders;
              modes = modes;
              moved = moved;
              _ } as l) ) as stmt)
      :: rest
      when Option.has_some (fixpoint_self fixpoint lparams) ->
      (* The loop is made where the impl was, or just after it where the
         wrapper was, nothing reading in between: it takes by move what the
         impl took that it still captures. *)
      let keep_moves l =
        Lambda {l with moved = List.filter (fun x -> List.mem x (free_vars_expr (Lambda l))) moved}
      in
      let inner_env = lambda_env env l in
      ( match try_loopify_ycomb ~outer_env:env ~fixpoint ~binders:(lambda_binders l) ~modes lparams ret_ty_opt lbody with
      | Some (lparams', lbody') -> (
        (* The loop no longer recurses, so the self-parameter and the wrapper
           that supplied it are scaffolding: the wrapper [go] becomes the loop
           itself, an ordinary lambda.  Only when the next statement is that
           wrapper ({!wraps}) and nothing after it names [go_impl].  The local
           fixpoints in the loop are lowered too, as in any other body. *)
        let self = fixpoint_self fixpoint lparams in
        let lbody' = process_stmts inner_env lbody' in
        match rest with
        | (Bind_variable (wid, (Declare_deduced _ as wtgt), Lambda w) as wrapper) :: rest'
          when wraps fixpoint w && not (List.exists (Id.equal id) (free_vars_body rest')) ->
          Bind_variable
            ( wid,
              wtgt,
              keep_moves
                { params = List.filter (fun (_, x) -> x <> self) lparams';
                  type_params = [];
                  fixpoint = Option.map (fun (f : local_fixpoint) -> {f with encoding = Lowered}) fixpoint;
                  binders = binders;
                  modes;
                  moved = [];
                  return_type = ret_ty_opt;
                  body = lbody';
                  capture = cap } )
          :: process_stmts (List.fold_left env_after env [stmt; wrapper]) rest'
        | _ ->
          Bind_variable
            (id, tgt, keep_moves
              { params = lparams';
              type_params = [];
              fixpoint = fixpoint;
              binders = binders;
              modes;
              moved = [];
                return_type = ret_ty_opt;
                body = lbody';
                capture = cap })
          :: process_stmts (env_after env stmt) rest )
      | None ->
        let lbody' = process_stmts inner_env lbody in
        Bind_variable (id, tgt, keep_moves
          { params = lparams;
          type_params = [];
          fixpoint = fixpoint;
          binders = binders;
          modes;
          moved = [];
            return_type = ret_ty_opt;
            body = lbody';
            capture = cap })
        :: process_stmts (env_after env stmt) rest )
    | stmt :: rest -> process_stmt env stmt :: process_stmts (env_after env stmt) rest
  and process_lambda env (l : lambda) = {l with body = process_stmts (lambda_env env l) l.body}
  and process_expr env expr =
    match expr with
    | Lambda l -> Lambda (process_lambda env l)
    | Call (res, f, args) ->
      Call (res, process_expr env f, map_args (process_expr env) args)
    | _ ->
      let each env stmt = (env_after env stmt, process_stmt env stmt) in
      map_expr ~fl:(fun ss -> snd (List.fold_left_map each env ss)) (process_expr env) (process_stmt env) Fun.id expr
  and process_stmt env = function
    | If {condition = cond; then_ = then_br; else_ = else_br} ->
      If {condition = process_expr env cond; then_ = process_stmts env then_br; else_ = process_stmts env else_br}
    | Block ss -> Block (process_stmts env ss)
    | Custom_match m ->
      let branches = List.map (fun (b : custom_branch) -> {b with body = process_stmts (custom_branch_env env b) b.body}) m.branches in
      let scrutinee = process_expr env m.scrutinee in
      Custom_match {m with scrutinee; branches}
    | Switch {scrutinee = scrut; enum = r; branches = branches; default = default} ->
      Switch {scrutinee = process_expr env scrut;
              enum = r;
              branches = List.map (fun (id, body) -> (id, process_stmts env body)) branches;
              default = Option.map (process_stmts env) default}
    | Match (scrut, branches, default) ->
      Match
        ( { scrut with expr = process_expr env scrut.expr },
          List.map
            (fun (br : branch) ->
              let env = branch_env env br in
              { br with
                extra_conditions = List.map (process_expr env) br.extra_conditions;
                body = process_stmts env br.body })
            branches,
          Option.map (process_stmts env) default )
    | While (cond, body) -> While (process_expr env cond, process_stmts env body)
    | Expression e -> Expression (process_expr env e)
    | Bind_variable (id, ty, e) -> Bind_variable (id, ty, process_expr env e)
    | Assign (lhs, e) -> Assign (process_expr env lhs, process_expr env e)
    | Return (Some e) -> Return (Some (process_expr env e))
    | s -> s
  in
  process_stmts outer_env body

(** {2:cofixpoints Cofixpoints}

    Cofixpoints (corecursive definitions) returning a standard coinductive type
    are suspended: wrapped in a [lazy_] thunk whole, or at the constructors
    whose arguments may run the corecursion.  This defers evaluation so the
    infinite corecursive structure is built on demand rather than eagerly.
    The recursion plan says which functions these are, before any is lowered
    ({!Core_plan.Recursion.Suspended}).

    {b Why loopification is unnecessary.}  The [lazy_] wrapper means the
    generated C++ function has this shape:

    {v
      shared_ptr<Stream<T>> smap(F f, shared_ptr<Stream<T>> s) {
        return Stream<T>::lazy_([=]() mutable -> shared_ptr<Stream<T>> {
          return Stream<T>::cons(f(hd(s)), smap(f, tl(s)));
        });
      }
    v}

    The entire body — including any recursive calls like [smap(f, tl(s))] —
    is captured inside a [[\=\]] lambda.  When [smap] is called, it {e never
    executes} the recursive call; it just constructs the closure and passes
    it to [lazy_()], which stores it as a thunk.  The function returns in
    O(1) stack frames.  The recursive call is only executed later, when a
    consumer forces the thunk (e.g. via [.v()]).  At that point the original
    call frame is long gone, so there is no stack accumulation.

    Even cofixpoints with multiple recursive calls (e.g. a coinductive tree
    with [Node n (infinite_tree (n+1)) (infinite_tree (n+2))]) are safe: each
    recursive call itself returns a [lazy_] thunk in O(1), so the total stack
    depth when the outer thunk is forced is still bounded.

    {b Why loopification would be incorrect.}  The TMC (Tail Modulo Cons)
    transform patches cons cells in place via [v_mut()], but coinductive
    types store their variant inside [crane::lazy<variant_t>] and expose
    only the immutable [v()] accessor.  Applying TMC to these bodies
    generates invalid C++ that references the nonexistent [v_mut()] method.

    {b Custom-extracted coinductive types} (e.g. [itree] in reified mode)
    bypass the [lazy_] wrapping because [Base.Table.is_coinductive_type] returns
    [false] for custom inductives.  Their bodies are normal (non-lazy) and
    flow through the standard loopification path.

    The post-pass {!loopify_inner_lambdas} is still applied to the full body
    so that any local fixpoints nested inside the thunk are
    loopified independently. *)

(** Why no loop of a function was made: the transform declined it
    ([Declined why]), or made none and left a call of the function in the
    body ([Left survived]), [survived] being the decline when something
    sharper than {!Analysis.survived_generically} is known. *)
type unlowered =
  | Declined of string
  | Left of string option

(** Apply nontail-recursion loopification, trying strategies in priority order:
    {ol
      {- {b TMC} ({!transform_tmc}): if the recursion plan lowers it "tail
         modulo cons" (each non-tail call the one call of a constructor
         chain), each return read as one of the plan's chains
         ({!branch_along}).}
      {- {b General nontail} ({!transform_nontail}): frame-based stack for all
         other patterns, including multi-call (e.g. fibonacci, tree traversal).}}

    @param param_inits Optional custom initialisers for shadow / [_self]
                       variables. Forwarded to {!transform_tmc} and
                       {!transform_nontail} so that method receivers can be
                       initialised directly from [this].
    @param fn_name     Optional function name for loop-comment annotations
                       (forwarded to {!transform_nontail}).
    @param loop        The loop the transform makes, whose ControlIR it must
                       agree with ({!checked_tail_loop},
                       {!checked_frame_machine})
    @param modulo_cons The chains the recursion is lowered tail modulo cons
                       around, where it is so planned ({!planned_strategy})
    @param shapes      The branches of that loop, where they are known
                       otherwise than from the chains ({!Tmc.branch_along})
    @param check       Call checker for identifying recursive calls
    @param tparams     Template parameter context
    @param adopted     A body calling back into this function, to adopt as a
                       second machine entry; see {!transform_nontail}
    @param entered_by  Which of the recursion plan's calls enter the machine
                       ({!entered_by_function}, {!entered_by_member})
    @param cursor      The input whose cells the loop tail modulo cons
                       recycles, where given
    @param varying     Which parameters the loop changes, as its ControlIR
                       says
    @param binders     The Core binders the parameters stand for
    @param parts       Which parameters every call passes a value stored in
                       what the caller passed for it
    @param params      Function parameters [(id, type)]
    @param modes       How each of [params] is passed, parallel to it
    @param ret_ty      Return type
    @param body        Function body statements
    @return what the transform did; see {!nontail_result}. *)
let apply_nontail_loopification ~unit ?(param_inits = []) ?fn_name ?adopted ?entered_by ?modulo_cons ?shapes ?cursor
    ?loop ~varying ?binders ~parts ~modes check tparams params ret_ty body =
  let declined reason =
    {body = body; outcome = Declined reason; machine = false}
  in
  let frame () =
    let counted =
      if Option.has_some adopted then None
      else
        counted_loop ~unit ~loop (fun ~jumped body ->
            transform_tail ~unit ~param_inits ~jumped ~varying ~parts ~modes tparams check params ret_ty body )
          check ret_ty body
    in
    match counted with
    | Some body -> {body; outcome = Frame; machine = true}
    | None ->
      let machine =
        checked_frame_machine ~unit loop (fun entered ->
            transform_nontail ~unit ?fn_name ?loop ~varying ?adopted ?entered_by ~entered ?binders ~parts ~modes check
              tparams params ret_ty body )
      in
      {body = Option.cata fst body machine; outcome = Frame; machine = Option.has_some machine}
  in
  (* A transform may discover mid-flight that the body's shape has no
     per-parameter correspondence to linearise (see {!Not_linearisable}).  That
     is a limitation, not a bug, so record a decline and keep the original
     body. *)
  try
  (* Tail modulo cons reads constructor cells around calls, which
     {!Core_plan.Normalize} took out into temporaries; it reads the body with them put
     back.  Everything else reads the normalized body. *)
  let restored = Cpp_passes.Temporaries.own_stmts body in
  (* The loop, where the plan lowers the function tail modulo cons: every
     call that is not a tail call is the one call of one of its chains
     ({!Core_plan.Recursion.Modulo_cons}), so the transform, which rewrites calls
     directly under a constructor, leaves none behind -- a body mixing a
     branch that conses onto the recursive result with one that scrutinises
     it has no plan to be.  A self-call left behind is the finished body
     disagreeing with the plan, a violation under [CRANE_CHECK_IR]; the
     function falls back to the frame stack. *)
  let tmc =
    match modulo_cons with
    | Some chains ->
      let tmc =
        checked_tail_loop ~unit loop (fun jumped ->
            transform_tmc ~unit ~param_inits ~jumped ?cursor ~varying ~parts ~modes
              ~shapes:(Option.default (chain_shapes chains) shapes)
              tparams check params ret_ty restored )
      in
      if classify check tmc = No_recursion then Some tmc
      else (
        Base.Probe.violation "tail modulo cons plan"
          (Pp.str "a self-call survived the transform the recursion plan's chains describe");
        None )
    | None -> None
  in
  match tmc with
  | Some tmc -> {body = tmc; outcome = Tmc; machine = true}
  | None -> frame ()
  with Not_linearisable reason -> declined reason

(** The name to show for a [Function] in the loopification report: the label of
    the outermost reference of its qualified name. *)
let fundef_display_name (path : phase Cpp_ir.Function.path) =
  let label =
    match fst path.outer with
    | GlobRef.ConstRef c -> Constant.label c
    | GlobRef.IndRef (ind, _) -> MutInd.label ind
    | GlobRef.ConstructRef ((ind, _), _) -> MutInd.label ind
    | GlobRef.VarRef v -> v
  in
  Id.to_string label

(** The loop a tail loop of the function [r] is: a local fixpoint's member,
    for a helper lifted for one; none for one lifted for a lambda. *)
let function_loop r =
  match Option.map Base.Lifted.site (Base.Lifted.of_ref r) with
  | Some (Fixpoint (occurrence, member)) -> Some (Control_ir.Loop.Member (occurrence, member))
  | Some (Let _) -> None
  | None -> Some (Control_ir.Loop.Function r)

(** The strategy of the function [r]: as the program's recursion plan has
    it ({!Core_plan.Recursion.strategy}), read off its Core body and its recursive
    group's before any of them was lowered, given the constructor fields planned
    behind the pointer.  A helper lifted out of a definition for one of its
    local fixpoints is planned by that fixpoint, and one lifted for a lambda a
    let binds by that let.

    A function the plan does not know, a violation, is not loopified, and
    neither is a member the backend generates itself -- a factory, a deep
    copy -- which has no Core body and no reference, and calls itself
    nowhere. *)
let planned_strategy ~unit r =
  match r with
  | None -> Core_plan.Recursion.No_loop
  | Some r -> (
    let pointer_fields = constructor_pointer_fields unit in
    let planned =
      match Option.map Base.Lifted.site (Base.Lifted.of_ref r) with
      | Some (Fixpoint (occurrence, member)) ->
        (Core_plan.Recursion.strategy_at (Unit_plan.Context.recursion unit)) ~pointer_fields (occurrence, member)
      | Some (Let occurrence) -> (Core_plan.Recursion.strategy_of_let (Unit_plan.Context.recursion unit)) occurrence
      | None -> (Core_plan.Recursion.strategy (Unit_plan.Context.recursion unit)) ~pointer_fields r
    in
    let what () = Pp.str (Base.Table.kername_of_global r) in
    match planned with
    | Some planned -> planned
    | None ->
      Base.Probe.violation "recursion plan" Pp.(str "the recursion plan does not know " ++ what ());
      No_loop )

(** The local fixpoints the machine of [r] may adopt, as the recursion plan
    has them ({!Core_plan.Recursion.adoptable}): a helper lifted for a local
    fixpoint's function is planned by it. *)
let planned_adoptable ~unit r =
  match Base.Lifted.of_ref r with
  | Some h -> (
    match Base.Lifted.fixpoint h with Some m -> (Core_plan.Recursion.adoptable_at (Unit_plan.Context.recursion unit)) m | None -> [] )
  | None -> (Core_plan.Recursion.adoptable_in (Unit_plan.Context.recursion unit)) r

(** The chains a strategy lowers tail modulo cons around, if it does. *)
let modulo_cons_chains = function
  | Core_plan.Recursion.Modulo_cons chains -> Some chains
  | No_loop | Tail_loop | Frame_stack | Suspended _ -> None

(* How each of [params], the parameters of the function [f], is passed, as
   [f] records it. *)
let function_modes (f : func) params = param_modes ~what:(fundef_display_name f.path) f.modes params

let after_tail_loop ~unit ?(strategy = Tail) ?survived ~tparams (f : func) params loop =
  report_outcome ?survived ~values:(group_of ~unit f) ~name:(fundef_display_name f.path) ~check:(survivors ~unit f) ~strategy
    (loopify_inner_lambdas ~unit ~tparams ~outer_env:params loop)

let modulo_cons_loop ~unit ~jumped ?cursor ~varying ~parts ~shapes ~tparams check (f : func) params body =
  let r = fst f.path.outer in
  let adopted () =
    find_adopted ~unit ~adoptable:(planned_adoptable ~unit r) body
  in
  if Option.has_some (adopted ()) then begin
    (* A loop tail modulo cons enters by no second entry, and the plan
       lowers so only a function every non-tail call of which is a chain's:
       a local fixpoint calling back into it is a call it would leave. *)
    Base.Probe.violation "control IR"
      Pp.(str "the loop tail modulo cons of " ++ str (Base.Table.kername_of_global r) ++ str " has a body to adopt");
    None
  end
  else
    let loop =
      transform_tmc ~unit ~jumped ?cursor ~varying ~parts ~modes:(function_modes f params) ~shapes tparams check params
        f.return_type
        (Cpp_passes.Temporaries.own_stmts body)
    in
    if classify (survivors ~unit f) loop = No_recursion then Some loop else None

(** Whether the body [ad] a machine adopts is the loop [entry] its
    ControlIR enters: the local fixpoint's function. *)
let adopts_entry ad (entry : Control_ir.Loop.t) =
  match entry with
  | Member (o, 0) -> Core.Occurrence.equal ad.Frame.Adopted.fixpoint o
  | Member _ | Function _ -> false

let frame_machine ~unit ~loop ?entry ?entered_pointers ~varying ~parts ~tparams check (f : func) params body =
  let r = fst f.path.outer in
  let found = find_adopted ~unit ~adoptable:(planned_adoptable ~unit r) body in
  (* What the machine adopts is its ControlIR's entry: a body found where
     there is none -- a fixpoint yielding another type than the function's --
     is left where it is, and the calls entering the machine are its loop's
     Continues. *)
  let adopted = if Option.has_some entry then found else None in
  let as_planned =
    match (adopted, entry) with
    | _, None -> true
    | Some ad, Some entry -> adopts_entry ad entry
    | None, Some _ -> false
  in
  let survived = Option.map decline_reason found in
  let declined = Error (Left survived) in
  if not as_planned then begin
    (* The plan has the machine adopt the entry, and Loopify could not
       install it: a fixpoint named as a value, or copied, say. *)
    Base.Probe.violation "control IR"
      Pp.(str "the machine of " ++ str (Base.Table.kername_of_global r)
          ++ str " does not adopt the entry its ControlIR enters");
    declined
  end
  else
    let counted =
      if Option.has_some adopted then None
      else
        counted_loop ~unit ~loop:(Some loop) (fun ~jumped body ->
            transform_tail ~unit ~jumped ~varying ~parts ~modes:(function_modes f params) tparams check params
              f.return_type body )
          check f.return_type body
    in
    match counted with
    | Some made -> Ok (made, survived)
    | None ->
    (* A machine leaving a call behind is the machine of its ControlIR
       where the calls entering it are its loop's: those it leaves are
       ordinary recursive calls there, each running a machine of its own,
       and its frames are laid out for the calls it takes alone. *)
    match
      checked_frame_machine ~unit (Some loop) (fun entered ->
          transform_nontail ~unit ~fn_name:(fundef_display_name f.path) ~loop ~varying ?adopted
            ?entered_by:(entered_by_definition r)
            ~entered ~binders:f.binders ?entered_pointers ~parts ~modes:(function_modes f params) check tparams params
            f.return_type body )
    with
    | Some (made, _) -> Ok (made, survived)
    | None -> declined

let record_unlowered ~unit ?(unlowered = Left None) (f : func) body =
  let name = fundef_display_name f.path in
  let check = survivors ~unit f in
  match (planned_strategy ~unit (Some (fst f.path.outer)), unlowered) with
  | No_loop, _ -> ()
  | Suspended _, _ -> record_outcome name deferred_cofixpoint
  | (Tail_loop | Modulo_cons _ | Frame_stack), Declined why -> record_outcome name (Declined why)
  | Tail_loop, Left survived -> ignore (report_outcome ?survived ~values:(group_of ~unit f) ~name ~check ~strategy:Tail body)
  | (Modulo_cons _ | Frame_stack), Left survived ->
    ignore (report_outcome ?survived ~values:(group_of ~unit f) ~name ~check ~strategy:Frame body)

let lower_local_tail_loops ~unit ~tparams stmts = loopify_inner_lambdas ~unit ~tail_only:true ~tparams stmts

let lower_function_locals ~unit ~tparams params body = loopify_inner_lambdas ~unit ~tparams ~outer_env:params body

let local_frame_machine ~unit ~nested ~member ~name ~binders ~varying ~parts ~modes ~tparams check params ret_ty body =
  let name = Id.to_string name in
  Option.bind
    (checked_frame_machine ~unit (Some (Control_ir.Loop.Member (fst member, snd member))) (fun entered ->
         transform_nontail ~unit ~fn_name:name ~loop:(Control_ir.Loop.Member (fst member, snd member)) ~nested ~varying
           ~binders
           ~entered_by:(entered_by_member member) ~entered ~parts ~modes check tparams
           params ret_ty body ) )
    (fun (machine, _) ->
      if classify check machine = No_recursion then
        Some (loopify_inner_lambdas ~unit ~tparams (report_outcome ~name ~check ~strategy:Frame machine))
      else None )

(** Why a method is not lowered to a machine or a loop tail modulo cons
    whose recursive call passes a receiver made in a turn: a frame or a cell
    keeps a pointer to the receiver, which that value does not outlive. *)
let value_receiver = "recursive call passes a value-type receiver, whose address cannot be stored in a frame"

(** Why a method is not lowered to a tail loop one of whose recursive calls
    makes the receiver it passes and reads the receiver in another argument:
    the receiver is parked before that argument is evaluated. *)
let rebuilt_receiver_read =
  "recursive call makes the receiver it passes and reads the receiver in another argument, which parking it overwrites"

(** The position of the receiver of the method [mf] among the arguments a
    C++ call of it writes: the registry's
    ({!Unit_plan.Cpp_names.lookup_method_this_pos}).  The method's own [this_position]
    counts the arrows of its Core type, and an erased one before the receiver
    -- a dictionary, a type binder kept under Conservative Types -- takes
    no argument.  A static method has no receiver to strip from a call: its
    calls never carry more arguments than it has parameters, so position
    [0] is never read. *)
let receiver_position (mf : meth) =
  match mf.receiver with
  | Static -> 0
  | Instance r -> (
    match Option.bind mf.globref Unit_plan.Cpp_state.is_registered_method with
    | Some (_, pos) -> pos
    | None -> r.this_position )

(** Transform a struct method by loopifying its body.

    Methods differ from free functions because recursive calls use
    [this->method(args)] rather than [f(args)]. To loopify, we introduce a
    synthetic [_self] parameter that replaces [this] in the body, allowing the
    loop to track which object is being processed across iterations.

    The transformation:
    + Reads the method's strategy off the recursion plan
      ({!planned_strategy}).
    + Creates a {!method_checker} for the global the method was made from.
    + Replaces [This] with [Local _self] throughout the body.
    + Adds [_self] (with the struct pointer type) to the parameter list.
    + Applies the appropriate loopification strategy.
    + For a tail loop, parks each receiver made in a turn ([park]) in
      [_self_store], declared ahead of the loop.
    + Prepends [_self = this] where the lowered body still names [_self].

    @param tparams        Type parameters
    @param self_ty        C++ type for the struct pointer (e.g.,
                          [Pointer (Const (Entity_application (...)))])
    @param mf             The method record to transform
    @param varying        Which of the receiver and the parameters the loop
                          varies, as its ControlIR says
    @param parts          Which of them every call passes a value stored in
                          what the caller passed for it
    @param park           The calls of a tail loop whose receiver is made in
                          the turn ({!Control_ir.Term.rebuilt})
    @param moves          The parameters a tail loop moves into their next
                          value, by call ({!Ownership_ir.Region.continue_moves})
    @param cursor         The input whose cells a loop tail modulo cons
                          recycles
    @return An [Method] field with the loopified body *)
let transform_method_own ~unit ?cursor ?moves ~varying ~parts ~park ~tparams ~self_ty (mf : meth) : field =
  (* [tparams] arrives holding only the enclosing struct's parameters.  A
     method's body is written under its own template header too, and a
     parameter declared there is the one most likely to constrain how the body
     may be rewritten -- a callable argument is a method parameter, never a
     struct one. *)
  let tparams = tparams @ mf.type_params in
  let n_params = List.length mf.params in
  let this_position = receiver_position mf in
  let name = Id.to_string mf.name in
  let strategy = planned_strategy ~unit mf.globref in
    ( match strategy with
    (* A suspended method returns in O(1) stack frames, as a function does. *)
    | Suspended _ ->
      record_outcome name deferred_cofixpoint;
      Method mf
    | No_loop ->
      Method mf
    | Tail_loop | Modulo_cons _ | Frame_stack ->
      let self_id = id_self in
      let body_with_self = List.map (this_to_self_stmt self_id) mf.body in
      let self_check =
        method_checker ~n_params ~has_self_param:true ~this_position mf.globref
      in
      (* A tail call whose receiver is a value made in the turn ([t::n(...)])
         is linearised by parking the value in a local that outlives the
         loop and recursing on that local instead, so the pointer stored for
         [_self] stays valid across the back-edge.  The parking assignment
         happens first, so a turn whose other arguments read the receiver is
         declined before this ({!rebuilt_receiver_read}).  Which turns park
         is the plan's [park] ({!Control_ir.Term.rebuilt}); every other turn
         passes a receiver derived from the loop's parameters. *)
      let self_store_ty =
        let rec pointee = function
          | Reference (_, t) | Const t -> pointee t
          | Pointer t | Shared_pointer t -> Some (strip_ref_and_const_type t)
          | _ -> None
        in
        pointee self_ty
      in
      let id_self_store = Id.of_string "_self_store" in
      let park_receivers body =
        let parked = ref 0 in
        let replace_at pos x l = List.mapi (fun i y -> if i = pos then x else y) l in
        let is_self r =
          match mf.globref with Some sr -> Base.Common.globref_equal r sr | None -> false
        in
        let parks (cs : signature) =
          match cs.occurrence with Some o -> List.exists (Core.Occurrence.equal o) park | None -> false in
        (* [park e] returns the rewritten self-call, with its value receiver
           replaced by a reference to the parking slot, or [None]. *)
        let park e =
          match e with
          | Call (cs, Entity (r, targs, x), args)
            when is_self r && List.length args > n_params && parks cs -> (
            let args_normal = args in
            match List.nth_opt args_normal this_position with
            | Some recv ->
              Some (recv, Call (cs, Entity (r, targs, x), replace_at this_position (Local id_self_store) args_normal))
            | None -> None )
          | _ -> None
        in
        let rec go_stmt s =
          match s with
          | Return (Some e) when park e <> None ->
            let (recv, call) = Option.get (park e) in
            incr parked;
            Block [Bind_variable (id_self_store, Existing, recv); Return (Some call)]
          | _ -> map_stmt (fun e -> e) go_stmt Fun.id s
        in
        let body' = List.map go_stmt body in
        (body', !parked)
      in
      let parked_body, parked =
        match (strategy, self_store_ty) with
        | Tail_loop, Some _ -> park_receivers body_with_self
        | _ -> (body_with_self, 0)
      in
      if parked <> List.length park then begin
        Base.Probe.violation "control lowering"
          Pp.(str "the tail loop of the method " ++ str name
              ++ str " has a turn making its receiver that no tail call parks");
        record_outcome name (Declined value_receiver);
        Method mf
      end else
      let body_with_self, self_store_ty = if parked = 0 then (body_with_self, None) else (parked_body, self_store_ty) in
      let self_param = (self_id, self_ty) in
      let augmented_params = self_param :: mf.params in
      (* The receiver is entered as [_self], a pointer to the object. *)
      let modes = Cpp_ir.Param_mode.receiver :: param_modes ~what:("the method " ^ name) mf.modes mf.params in
      let lowered =
        match strategy with
        | Tail_loop ->
          Some
            (report_outcome ~name ~check:(method_survivors ~unit mf) ~strategy:Tail
               (let loop = Option.bind mf.globref function_loop in
                checked_tail_loop ~unit loop (fun jumped ->
                    transform_tail ~unit ~param_inits:[(self_id, This)] ~jumped ?moves ~varying ~parts ~modes tparams
                      (planned_jumps ~unit loop self_check) augmented_params mf.return_type body_with_self ) ) )
        | Modulo_cons _ | Frame_stack ->
          let fn_name = Some name in
          let loop = Option.bind mf.globref function_loop in
          (* Lowered from its ControlIR, a method's calls taken are those its
             loop continues by, and the cells built around them its turns'. *)
          let check = planned_jumps ~unit loop self_check in
          let shapes =
            Option.map (fun t -> Tmc.control_shapes (Control_ir.Term.continues_into t))
              (Option.bind loop (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)))
          in
          let r =
            apply_nontail_loopification ~unit
              ?entered_by:(Option.map entered_by_function mf.globref)
              ~param_inits:[(self_id, This)]
              ~binders:
                ( (match mf.receiver_binder with Some b -> [(self_id, b)] | None -> [])
                @ mf.binders )
              ?fn_name ?modulo_cons:(modulo_cons_chains strategy) ?shapes ?cursor ?loop ~varying ~parts ~modes
              check tparams
              augmented_params mf.return_type body_with_self
          in
          let body' =
            report_outcome ~name ~check:(method_survivors ~unit mf) ~strategy:r.outcome
              r.body
          in
          if r.outcome = Frame && not r.machine then None else Some body'
        | No_loop | Suspended _ -> CErrors.anomaly (Pp.str "loopify: no loop cannot appear here")
      in
      match lowered with
      | None -> Method mf
      | Some body' ->
      (* Declare the parking slot outside the loop so the pointer taken to it
         on the back-edge stays valid for the next iteration. *)
      let body' =
        match self_store_ty with
        | Some ty -> Declare (id_self_store, ty, None) :: body'
        | None -> body'
      in
      (* A loop varying the receiver initialises its own copy of it from
         [this]; any other reads [_self] as it was on entry. *)
      if List.exists (Id.equal self_id) (free_vars_body body') then
        let init_self = Cpp_ir.Typed.bind (self_id) (self_ty) (This) in
        Method {mf with body = init_self :: body'}
      else
        Method {mf with body = body'} )

let record_unlowered_method ~unit mf =
  let check = method_survivors ~unit mf in
  let name = Id.to_string mf.name in
  match planned_strategy ~unit mf.globref with
  | No_loop -> ()
  | Suspended _ -> record_outcome name deferred_cofixpoint
  | Tail_loop -> ignore (report_outcome ~name ~check ~strategy:Tail mf.body)
  | Modulo_cons _ | Frame_stack -> ignore (report_outcome ~name ~check ~strategy:Frame mf.body)

