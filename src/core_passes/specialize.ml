(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A recursive function specialized to the lambda a definition passes it.
    See [core_specialize.mli]. *)

open Names

let same = GlobRef.CanOrd.equal

(** {1 Definitions} *)

type def = Term of Core.Expr.extracted * Core.Type.extracted | Fix of Core.Recursion.Definition.extracted

let definitions struc =
  let defs = ref Core.Ref.User.Map.empty in
  let add r d = defs := Core.Ref.User.Map.add r d !defs in
  let rec elems l =
    List.iter
      (fun (_, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; body = b; type_ = ty}) ->
          add r (Term (b, ty))
        | Core.Module.Structure_item.Declaration (Core.Decl.Recursive_group {head = fd; tail = []}) ->
          add fd.entity (Fix fd)
        | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {items = l; _}; _} -> elems l
        | _ -> ())
      l
  in
  List.iter (fun (_, l) -> elems l) struc;
  !defs

(* The body of the global [use] names, where this pass may unfold it, at the
   type arguments the use wrote for its variables: its annotations name the
   definition's own type variables, which mean something else where the body
   lands.  [None] for a mapped global, whose text is what is emitted, and
   where the use did not write an argument for every variable its type
   mentions -- an open instantiation is declined, not guessed. *)
let body_of defs (use : Core.Global_use.extracted) =
  let g = use.callee in
  if Base.Table.is_custom g then None
  else
    let at body ty =
      let n = Base.Core_util.type_maxvar ty in
      if n = 0 then Some body
      else if Base.Core_util.written_covers use n then
        Some (Base.Core_util.instantiate_body ~reader:"core_specialize.body_of" use body)
      else None
    in
    match Core.Ref.User.Map.find_opt g defs with
    | Some (Term (b, ty)) -> at b ty
    | Some (Fix fd) -> at fd.body fd.type_
    | None -> None

(* The type of the call [use] applied to [nargs] arguments, read at the type
   arguments the use wrote; [None] where {!body_of} would decline, or the
   global's type has fewer arrows. *)
let call_type defs (use : Core.Global_use.extracted) nargs =
  let ty =
    match Core.Ref.User.Map.find_opt use.callee defs with
    | Some (Term (_, ty)) -> Some ty
    | Some (Fix fd) -> Some fd.type_
    | None -> None
  in
  Option.bind ty (fun ty ->
      let n = Base.Core_util.type_maxvar ty in
      if n <> 0 && not (Base.Core_util.written_covers use n) then None
      else
        let ty =
          if n = 0 then ty else Base.Core_util.instantiate_written ~reader:"core_specialize.call_type" use ty
        in
        let rec drop k t =
          if k = 0 then Some t
          else match Base.Core_util.core_resolve t with
            | Core.Type.Arrow {result = r; _} -> drop (k - 1) r
            | _ -> None
        in
        drop nargs ty)

(** {1 Terms} *)

(* A term whose evaluation computes nothing, and so may be duplicated or
   dropped. *)
let rec is_value = function
  | Core.Expr.Bound_variable _
  | Core.Expr.Global _
  | Core.Expr.Lambda _
  | Core.Expr.UInt63 _
  | Core.Expr.Numeral _
  | Core.Expr.Float64 _
  | Core.Expr.String _
  | Core.Expr.Erased_value _ -> true
  | Core.Expr.Construct {arguments = a; _} | Core.Expr.Tuple a -> List.for_all is_value a
  | Core.Expr.Coerce {value = a; _}
  | Core.Expr.Boxed_value {value = a; _}
  | Core.Expr.Lambda_group_barrier {value = a; _} ->
    is_value a
  | _ -> false

(* [b] applied to [args], its leading lambdas instantiated: a value
   argument is substituted, any other is bound once by a [let] where its
   parameter is read more than once.  Arguments past [b]'s lambdas stay
   applied; [None] if there are fewer arguments than lambdas. *)
let instantiate b args =
  let params, body = Base.Core_util.collect_lams b in
  let n = List.length params in
  if List.length args < n then None
  else
    let now = List.filteri (fun i _ -> i < n) args
    and later = List.filteri (fun i _ -> i >= n) args in
    (* Outermost parameter first: [now] in order, [params] innermost first. *)
    let rec go body i = function
      | [] -> body
      | (a, (id, ty)) :: rest ->
        (* [a] lives outside every lambda; here it is under the [n - i - 1]
           still bound outside the one being instantiated. *)
        let a = Base.Core_util.ast_lift (n - i - 1) a in
        let body' =
          if is_value a || Base.Core_util.nb_occur_match body <= 1 then Base.Core_util.ast_subst a body
          else Core.Expr.Let {binder = id; binder_type = ty; value = a; body; occurrence = Core.Occurrence.fresh ()}
        in
        go body' (i + 1) rest
    in
    (* Instantiate the innermost first, so each step substitutes [Core.Expr.Bound_variable 1]. *)
    let pairs = List.rev (List.combine now (List.rev params)) in
    let body = go body 0 pairs in
    Some (if later = [] then body else Core.Expr.Apply {callee = body; arguments = later})

(* What a known-constructor argument is: a constructor, or a call to a
   definition whose body is one. *)
let known_ctor defs e =
  match e with
  | Core.Expr.Construct _ -> Some e
  | Core.Expr.Apply {callee = Core.Expr.Global use; arguments = args} -> (
    match body_of defs use with
    | Some b -> (
      match (snd (Base.Core_util.collect_lams b), instantiate b args) with
      | Core.Expr.Construct _, Some e' -> Some (Base.Core_util.normalize e')
      | _ -> None )
    | None -> None )
  | Core.Expr.Global use -> (
    match body_of defs use with Some (Core.Expr.Construct _ as c) -> Some c | _ -> None )
  | _ -> None

(* [e] with each [let] of a value read at most once substituted: a
   constructor bound by a beta-reduction is then matched where it is used. *)
let rec subst_value_lets e =
  match Base.Core_util.ast_map subst_value_lets e with
  | Core.Expr.Let {value = c; body = b; _} when is_value c && Base.Core_util.nb_occur_match b <= 1 ->
    Base.Core_util.ast_subst c b
  | e -> e

(** {1 Rewrites} *)

(* [b], the body of the fixpoint [use] calls, with its calls of itself at
   [use]'s type arguments: a self-call names the fixpoint at its own
   variables, which is to say at the type arguments it is called at. *)
let self_calls_at (use : Core.Global_use.extracted) b =
  let rec go e =
    match Base.Core_util.ast_map go e with
    | Core.Expr.Global u when same u.callee use.callee && Core.Global_use.written_evidence u = [] ->
      Core.Expr.Global (Core.Global_use.refresh use)
    | e -> e
  in
  go b

(* How many nodes of [e] satisfy [p]. *)
let count p e =
  let n = ref 0 in
  let rec go e =
    if p e then incr n;
    ignore (Base.Core_util.ast_map (fun e -> go e; e) e)
  in
  go e;
  !n

(* Whether a step of a fixpoint left [e'] in place of the call [args] are
   passed to: one that reaches a local fixpoint is not taken
   (frame_box_pointer_scope: the application of the local fixpoint it
   exposed was lowered without a type), nor one that leaves a match the
   arguments did not hold, which stopped at an argument that is not a
   constructor and reads worse than the call (ram_ops: [nth 0 l d] became
   a match on [l]). *)
let reduced_away args e' =
  let fix = function Core.Expr.Fixpoint _ | Core.Expr.Cofixpoint _ -> true | _ -> false in
  let match_ = function Core.Expr.Match _ -> true | _ -> false in
  let in_args p = List.fold_left (fun n a -> n + count p a) 0 args in
  count fix e' = 0 && count match_ e' <= in_args match_

(* The arguments of the call [use args] to a fixpoint whose body matches on
   one of its parameters first, each [Some] where it is a constructor and
   the parameter the one matched: there the call reduces by one step of the
   fixpoint, on a smaller constructor at each recursive call. *)
let matched_construct defs (use : Core.Global_use.extracted) args =
  let none = List.map (fun _ -> None) args in
  match Core.Ref.User.Map.find_opt use.callee defs with
  | Some (Fix fd) -> (
    let params, body = Base.Core_util.collect_lams fd.body in
    let n = List.length params in
    match body with
    | Core.Expr.Match {scrutinee = Core.Expr.Bound_variable {index = i; _}; _} when i <= n ->
      List.mapi (fun j a -> match a with Core.Expr.Construct _ when j = n - i -> Some a | _ -> None) args
    | _ -> none )
  | _ -> none

(** Unfolds allowed below one rewrite: a bound on compile-time work, not on
    what is profitable, which the size test decides. *)
let fuel = 16

(** Unfolds tried in one declaration, kept or not.  [fuel] bounds how deep
    unfolding nests, but each level settles its result in up to [fuel] rounds,
    each of which may unfold every call again, so the work [fuel] allows grows
    like its factorial: an accumulating argument, [eval (v :: env) b] inside
    [eval], is a known constructor at every level.  Every unfold, wherever it
    nests, draws on this one supply, so a declaration costs at most this many
    settles however its calls unfold. *)
let budget = 1024

(* [e] with its calls unfolded where an argument is a known constructor, and
   pushed into a match argument where that lets a branch unfold.  [shrunk]
   is set when anything is rewritten. *)
let rec reduce ?(iota = false) defs left shrunk fuel e =
  let e = Base.Core_util.ast_map (reduce ~iota defs left shrunk fuel) e in
  match e with
  | Core.Expr.Apply {callee = Core.Expr.Global ({callee = g; _} as use); arguments = args} when fuel > 0 && !left > 0 -> (
    match unfold ~iota defs left shrunk fuel use args with
    | Some e' -> e'
    | None -> if iota then e else Option.default e (push defs left shrunk fuel use args) )
  | _ -> e

(* The call [use args] with the global's body instantiated, its arguments
   that are known constructors in place, then settled: kept only if
   smaller than the call. *)
and unfold ~iota defs left shrunk fuel use args =
  let known = if iota then matched_construct defs use args else List.map (known_ctor defs) args in
  if List.for_all Option.is_empty known || !left <= 0 then None
  else
    match body_of defs use with
    | None -> None
    | Some b -> (
      decr left;
      let b = if iota then self_calls_at use b else b in
      let args' = List.map2 (fun a k -> Option.default a k) args known in
      match instantiate b args' with
      | None -> None
      | Some e ->
        let e' = settle ~iota defs left (fuel - 1) e in
        if ((not iota) || reduced_away args e') && Base.Core_util.ast_size e' < Base.Core_util.ast_size (Core.Expr.Apply {callee = Core.Expr.Global use;
                                                                  arguments = args}) then (
          shrunk := true;
          Some e' )
        else None )

(* [e] normalized and reduced until neither changes it: an unfolding below
   exposes a match on a constructor, or a lambda applied, for the next
   normalization; within [fuel] rounds. *)
and settle ?(iota = false) defs left fuel e =
  let rec go n e =
    let changed = ref false in
    let simplify e = Base.Core_util.normalize (subst_value_lets e) in
    (* A step of a fixpoint binds the matched constructor's fields by
       [let]s, put in place for the step it then exposes. *)
    let simplify = if iota then fun e -> simplify (simplify e) else simplify in
    let e' = simplify (reduce ~iota defs left changed fuel (simplify e)) in
    if !changed && n > 0 then go (n - 1) e' else e'
  in
  go fuel e

(* The call [use args], one argument a match and the others values, pushed
   into the match's branches: kept only if some branch unfolds. *)
and push defs left shrunk fuel use args =
  let rec split before = function
    | Core.Expr.Match {scrutinee_type = ty; scrutinee = s; branches = brs; occurrence = occ} :: after
      when List.for_all is_value before && List.for_all is_value after ->
      Some (List.rev before, ty, s, brs, occ, after)
    | a :: after -> split (a :: before) after
    | [] -> None
  in
  match split [] args with
  | None -> None
  | Some (before, ty, s, brs, occ, after) ->
    let any = ref false in
    (* Each branch now ends in the call, so it has the call's type, not the
       argument's; where that type is not known the push is declined. *)
    match call_type defs use (List.length before + 1 + List.length after) with
    | None -> None
    | Some rty ->
    let brs' =
      Array.map
        (fun ({Core.Match.Branch.binders = ids; result_type = bty; body = b; _} as br) ->
          let k = List.length ids in
          let lift = List.map (Base.Core_util.ast_lift k) in
          let call = Core.Expr.Apply {callee = Core.Expr.Global use; arguments = lift before @ [b] @ lift after} in
          let call' = settle defs left fuel call in
          if Base.Core_util.ast_size call' < Base.Core_util.ast_size call then (
            any := true;
            {br with Core.Match.Branch.body = call'; result_type = rty} )
          else
            (* Unreduced, the branch's value is still what it was -- the
               result of a match, typed by the branch -- and is passed by
               name, so it keeps that type rather than taking one from the
               parameter it now meets. *)
            let lift1 = List.map (Base.Core_util.ast_lift (k + 1)) in
            { br with
              Core.Match.Branch.body =
                Core.Expr.Let
                  { binder = Core.Binder_name.Source (Id.of_string "step");
                    binder_type = bty;
                    value = b;
                    body =
                      Core.Expr.Apply
                        { callee = Core.Expr.Global use;
                          arguments = lift1 before @ [Core.Expr.fresh_rel 1] @ lift1 after };
                    occurrence = Core.Occurrence.fresh () };
              result_type = rty } )
        brs
    in
    if !any then (
      shrunk := true;
      Some (Core.Expr.Match {scrutinee_type = ty; scrutinee = s; branches = brs'; occurrence = occ}) )
    else None

(** {1 Specialization} *)

(* The parameters of [fd], outermost first, and its body under them. *)
let params_of (fd : Core.Recursion.Definition.extracted) =
  let ps, body = Base.Core_util.collect_lams fd.body in
  (List.rev ps, body)

(* Whether every occurrence of [f] in its body [b], under its [k] parameters,
   is a call passing parameter [j] (outermost first) unchanged. *)
let static_param f k j b =
  let exception No in
  let rec walk d e =
    match e with
    | Core.Expr.Apply {callee = Core.Expr.Global {callee = g; _}; arguments = a} when same g f ->
      ( match List.nth_opt a j with
      | Some (Core.Expr.Bound_variable {index = i; _}) when i = k - j + d -> ()
      | _ -> raise_notrace No );
      List.iter (walk d) a
    | Core.Expr.Global {callee = g; _} when same g f -> raise_notrace No
    | _ -> ignore (Base.Core_util.ast_map_lift (fun d e -> walk d e; e) d e)
  in
  try walk 0 b; true with No -> false

(* [ty]'s arrow at position [j] dropped, and its domains, outermost first. *)
let rec drop_domain j ty =
  match (j, Base.Core_util.core_resolve ty) with
  | 0, Core.Type.Arrow {result = c; _} -> Some c
  | j, Core.Type.Arrow {parameter = d; result = c} ->
    Option.map (fun c -> Core.Type.Arrow {parameter = d; result = c}) (drop_domain (j - 1) c)
  | _ -> None

(* The first [n] domains of [ty], outermost first; [None] if it has fewer
   arrows. *)
let rec domains n ty =
  if n = 0 then Some []
  else
    match Base.Core_util.core_resolve ty with
    | Core.Type.Arrow {parameter = d; result = c} -> Option.map (fun ds -> d :: ds) (domains (n - 1) c)
    | _ -> None

(** [specialize f fd use args] is the call [f args] (at the type arguments
    [use] wrote) with [f] specialized to the lambda among [args] that it passes
    unchanged to itself: a local fixpoint applied to the other arguments. *)
let specialize f (fd : Core.Recursion.Definition.extracted) use args =
  let ps, b0 = params_of fd in
  let k = List.length ps in
  let candidate j a = j < k && (match a with Core.Expr.Lambda _ -> true | _ -> false) && static_param f k j b0 in
  match List.find_opt (fun (j, a) -> candidate j a) (List.mapi (fun j a -> (j, a)) args) with
  | None -> None
  | Some (j, lam) -> (
    if not (Base.Core_util.written_covers use (Base.Core_util.type_maxvar fd.type_)) then None
    else
      let inst = Base.Core_util.instantiate_written ~reader:"core_specialize.specialize" use in
      let fty = inst fd.type_ in
      match (drop_domain j fty, domains k fty) with
      | Some spec_ty, Some doms ->
        (* The recursive calls, on the parameters' own [b_rec] placed under
           the [k - 1] remaining parameters and the fixpoint's binder. *)
        let rec self d e =
          match e with
          | Core.Expr.Apply {callee = Core.Expr.Global {callee = g; _}; arguments = a} when same g f ->
            let a = List.map (self d) a in
            Core.Expr.Apply {callee = Core.Expr.fresh_rel (d + k); arguments = List.filteri (fun i _ -> i <> j) a}
          | _ -> Base.Core_util.ast_map_lift self d e
        in
        let b_rec =
          Base.Core_util.instantiate_body ~reader:"core_specialize.specialize" use (self 0 fd.body)
        in
        let q i = Core.Expr.fresh_rel (k - 1 - i) in
        let args_b =
          List.init k (fun i ->
              if i < j then q i else if i = j then Base.Core_util.ast_lift k lam else q (i - 1))
        in
        let qs =
          List.rev
            (List.filteri (fun i _ -> i <> j)
               (List.map2 (fun (id, _) d -> (id, d)) ps doms))
        in
        let fid = Base.Common.label_of_r f in
        let fix =
          (* [b_rec] has exactly [k] lambdas, and the lambda among [args_b]
             is a value, so it is substituted for its parameter. *)
          let body = Option.get (instantiate b_rec args_b) in
          Core.Expr.Fixpoint
            (Core.Recursion.Group.singleton fid spec_ty (Base.Core_util.named_lams qs body) (Core.Occurrence.fresh ()))
        in
        let rest = List.filteri (fun i _ -> i <> j) args in
        Some (if rest = [] then fix else Core.Expr.Apply {callee = fix; arguments = rest})
      | _ -> None )

(** The declaration [r := body] with its call specialized and simplified,
    when that shrinks it. *)
let decl defs r body ty =
  let ps, inner = Base.Core_util.collect_lams body in
  match inner with
  | Core.Expr.Apply {callee = Core.Expr.Global ({callee = f; _} as use);
                     arguments = args} when not (Base.Table.is_custom r) -> (
    match Core.Ref.User.Map.find_opt f defs with
    | Some (Fix fd) when not (Base.Table.is_custom f) -> (
      match specialize f fd use args with
      | None -> None
      | Some spec ->
        let shrunk = ref false and left = ref budget in
        let spec = reduce defs left shrunk fuel (Base.Core_util.normalize spec) in
        (* Only as the definition's own fixpoint: a fixpoint left local is
           translated without the whole-body suspension a corecursive one
           calling itself outside its constructors needs. *)
        if not !shrunk then None
        else
          match Modutil.decl_of_term r (Base.Core_util.named_lams ps spec) ty with
          | Core.Decl.Recursive_group _ as d -> Some d
          | _ -> None )
    | _ -> None )
  | _ -> None

(** [body] with each call of a fixpoint on a constructor in the parameter
    it matches reduced, where that shrinks it.  What the reduction leaves
    around a reduced call is folded: a comparison of one value with itself
    ({!Base.Core_util.fold_self_comparison}), [Nat.ltb a (fold_left g [] a)]
    is [false]; a match on a constructor its branch binds nothing of,
    [match String.get 0 "" with Some c => c | None => d], is [d].  Nothing
    else is simplified: the body normalized whole made a local fixpoint's
    closed base case a value its call was then applied to. *)
let reduce_matched defs body =
  let shrunk = ref false and left = ref budget in
  let body' = reduce ~iota:true defs left shrunk fuel body in
  if not !shrunk then body
  else
    let rec fold e =
      match Base.Core_util.ast_map fold e with
      | Core.Expr.Apply {callee = f; arguments = args} as e ->
        Option.default e (Base.Core_util.fold_self_comparison f args)
      | Core.Expr.Match _ as e -> Option.default e (Base.Core_util.taken_branch e)
      | e -> e
    in
    fold body'

(** {1 Continuations of a loop} *)

(* How many uses of the functions [members], or of the variables of its scope
   [local] says are such functions too, by index, [e] makes inside a lambda
   or a local fixpoint: code a loop of theirs cannot step through, since it
   runs only when the closure is called. *)
let enclosed_uses ?(local = fun _ -> false) members e =
  let n = ref 0 in
  let rec go enclosed depth e =
    match e with
    | Core.Expr.Global {callee = g; _} when enclosed && List.exists (same g) members -> incr n
    | Core.Expr.Bound_variable {index = i; _} when enclosed && i > depth && local (i - depth) -> incr n
    | Core.Expr.Lambda {body; _} -> go true (depth + 1) body
    | Core.Expr.Fixpoint g | Core.Expr.Cofixpoint g ->
      let k = Core.Recursion.Group.length g in
      Array.iter (fun (m : _ Core.Recursion.Member.at) -> go true (depth + k) m.body) g.members
    | Core.Expr.Let {value; body; _} ->
      go enclosed depth value;
      go enclosed (depth + 1) body
    | Core.Expr.Match {scrutinee; branches; _} ->
      go enclosed depth scrutinee;
      Array.iter
        (fun (b : _ Core.Match.Branch.at) -> go enclosed (depth + List.length b.binders) b.body)
        branches
    | e -> Base.Core_util.ast_iter (go enclosed depth) e
  in
  go false 0 e;
  !n

(* How many uses of the functions [members] [e] makes as values: inside a
   lambda, or named without being called.  A local fixpoint's body is not
   enclosed here: a machine of theirs may adopt it as an entry. *)
let value_uses members e =
  let n = ref 0 in
  let member g = List.exists (same g) members in
  let rec go enclosed e =
    match e with
    | Core.Expr.Global {callee = g; _} when member g -> incr n
    | Core.Expr.Apply {callee = Core.Expr.Global {callee = g; _}; arguments} when member g ->
      if enclosed then incr n;
      List.iter (go enclosed) arguments
    | Core.Expr.Lambda {body; _} -> go true body
    | Core.Expr.Fixpoint g | Core.Expr.Cofixpoint g ->
      Array.iter (fun (m : _ Core.Recursion.Member.at) -> go enclosed (snd (Base.Core_util.collect_lams m.body))) g.members
    | e -> Base.Core_util.ast_iter (go enclosed) e
  in
  go false e;
  !n

(* [a], a function of [members] named as a value, as the lambda calling it
   with one argument, at the type [defs] gives it where [a] is used. *)
let eta_member defs members a =
  match a with
  | Core.Expr.Global ({callee = g; _} as use) when List.exists (same g) members -> (
    match Option.map Base.Core_util.core_resolve (call_type defs use 0) with
    | Some (Core.Type.Arrow {parameter = d; _}) ->
      Core.Expr.Lambda
        { parameter = Core.Binder_name.Generated (Id.of_string "x");
          parameter_type = d;
          body = Core.Expr.Apply {callee = Base.Core_util.ast_lift 1 a; arguments = [Core.Expr.fresh_rel 1]} }
    | _ -> a )
  | a -> a

(* The call [use args] of the fixpoint defined as [fd], one of whose
   arguments is a function of [members] or a lambda calling one, specialized
   to it ({!specialize}): a local fixpoint applied to the other arguments,
   normalized on its own, which calls [members] where the call ran the
   closure.  [None] unless that takes a use of [members] as a value away. *)
let specialize_traversal defs members (fd : Core.Recursion.Definition.extracted) use args =
  (* A lambda reading a variable of the scope would make the copy a
     fixpoint capturing it, which a machine adopting it carries in its
     frames at the type the scope binds it; only a closed one is taken. *)
  let closes a =
    match a with
    | Core.Expr.Global {callee = g; _} -> List.exists (same g) members
    | Core.Expr.Lambda _ -> value_uses members a > 0 && not (Base.Core_util.ast_occurs_itvl 1 max_int a)
    | _ -> false
  in
  (* A function generic in a type constructor -- a monad, say -- is left
     alone: the specialized copy would be read at the constructor applied,
     which type reconstruction does not recover for its body. *)
  let higher_kinded = Base.Core_util.exists_core_type (function Core.Type.Variable_app _ -> true | _ -> false) fd.type_ in
  if Base.Table.is_custom fd.entity || higher_kinded || List.exists (same fd.entity) members
     || not (List.exists closes args)
  then None
  else
    let before = List.fold_left (fun n a -> n + value_uses members a) 0 args in
    match specialize fd.entity fd use (List.map (eta_member defs members) args) with
    | Some spec ->
      let spec = Base.Core_util.normalize spec in
      if value_uses members spec < before then Some spec else None
    | None -> None

(** [body], of a member of the recursive group [members] that is
    loopified, with each call of a definition that is no fixpoint unfolded
    where one of its arguments is a closure calling the group and the
    unfolding takes such a call out of every closure: [bind (eval a) (fun x
    => .. eval b ..)] is [match eval a with Some x => .. eval b .. | None =>
    None], each call of [eval] then a step of the loop rather than a call
    from inside a continuation the loop never sees.  In the body of a local
    fixpoint its own functions count as the group's do: it is lowered as a
    loop too, whose steps are its calls.  The unfolded call is normalized on
    its own, and nothing else in [body] is. *)
let unfold_continuations defs members body =
  let left = ref budget in
  (* [e], a call of a definition that is no fixpoint, unfolded where that
     takes a call of [members], or of the enclosing local fixpoints'
     functions, those bound at the levels [locals], out of every closure. *)
  let unfolded locals depth e =
    let enclosed_uses = enclosed_uses ~local:(fun i -> List.mem (depth - i) locals) in
    match e with
    | Core.Expr.Apply {callee = Core.Expr.Global use; arguments = args}
      when !left > 0
           && (match Core.Ref.User.Map.find_opt use.callee defs with Some (Term _) -> true | _ -> false)
           && List.exists (fun a -> enclosed_uses members a > 0) args -> (
      let e' =
        Option.bind (body_of defs use) (fun b ->
            decr left;
            Option.map (fun e -> Base.Core_util.normalize (subst_value_lets e)) (instantiate b args) )
      in
      match e' with
      | Some e' when enclosed_uses members e' < enclosed_uses members e -> Some e'
      | _ -> None )
    | _ -> None
  in
  let rec go locals depth e =
    match e with
    | Core.Expr.Apply {callee = Core.Expr.Global use; arguments = args}
      when !left > 0
           && (match Core.Ref.User.Map.find_opt use.callee defs with Some (Fix _) -> true | _ -> false) -> (
      let specialized =
        match Core.Ref.User.Map.find_opt use.callee defs with
        | Some (Fix fd) -> specialize_traversal defs members fd use args
        | Some (Term _) | None -> None
      in
      match specialized with
      | Some e' ->
        decr left;
        go locals depth e'
      | None -> under locals depth e )
    | Core.Expr.Apply {callee = Core.Expr.Global _; _} -> (
      match unfolded locals depth e with
      | Some e' -> go locals depth e'
      | None -> (
        (* A call unfolded inside an argument may be what kept this one's
           closure closed: in [bind r (fun a => bind s (fun b => .. eval ..))]
           the outer call takes [eval] out of every closure only once the
           inner one has. *)
        let left_before = !left in
        let e = under locals depth e in
        match if !left < left_before then unfolded locals depth e else None with
        | Some e' -> go locals depth e'
        | None -> e ) )
    | Core.Expr.Fixpoint g ->
      let own = List.init (Core.Recursion.Group.length g) (fun i -> depth + i) in
      under (own @ locals) depth e
    | e -> under locals depth e
  and under locals depth e = Base.Core_util.ast_map_lift (go locals) depth e in
  go [] 0 body

let structure struc =
  let defs = definitions struc in
  let rec elems l =
    List.map
      (fun (lbl, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; body; type_ = ty}) -> (
          match decl defs r body ty with
          | Some d -> (lbl, Core.Module.Structure_item.Declaration d)
          | None when Base.Table.is_custom r -> (lbl, se)
          | None ->
            (lbl, Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; body = reduce_matched defs body; type_ = ty})) )
        | Core.Module.Structure_item.Declaration (Core.Decl.Recursive_group fds) ->
          let member (fd : Core.Recursion.Definition.extracted) =
            if Base.Table.is_custom fd.entity then fd else {fd with body = reduce_matched defs fd.body}
          in
          (lbl, Core.Module.Structure_item.Declaration (Core.Decl.Recursive_group (Core.Nonempty.map member fds)))
        | Core.Module.Structure_item.Module
          ({Core.Module.expr = Core.Module.Expr.Structure {path = mp; items = l}; _} as m)
          ->
          let expr = Core.Module.Expr.Structure {path = mp; items = elems l} in
          (lbl, Core.Module.Structure_item.Module {m with Core.Module.expr})
        | se -> (lbl, se))
      l
  in
  List.map (fun (mp, l) -> (mp, elems l)) struc

let continuations struc =
  let defs = definitions struc in
  let rec elems l =
    List.map
      (fun (lbl, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Value ({entity; body; _} as v))
          when Base.Table.should_loopify entity && not (Base.Table.is_custom entity) ->
          (* Its local fixpoints are lowered as loops. *)
          (lbl, Core.Module.Structure_item.Declaration (Core.Decl.Value {v with body = unfold_continuations defs [] body}))
        | Core.Module.Structure_item.Declaration (Core.Decl.Recursive_group fds) ->
          let members = List.map (fun (fd : Core.Recursion.Definition.extracted) -> fd.entity) (Core.Nonempty.to_list fds) in
          let member (fd : Core.Recursion.Definition.extracted) =
            if Base.Table.is_custom fd.entity || not (Base.Table.should_loopify fd.entity) then fd
            else {fd with body = unfold_continuations defs members fd.body}
          in
          (lbl, Core.Module.Structure_item.Declaration (Core.Decl.Recursive_group (Core.Nonempty.map member fds)))
        | Core.Module.Structure_item.Module
          ({Core.Module.expr = Core.Module.Expr.Structure {path = mp; items = l}; _} as m)
          ->
          let expr = Core.Module.Expr.Structure {path = mp; items = elems l} in
          (lbl, Core.Module.Structure_item.Module {m with Core.Module.expr})
        | se -> (lbl, se))
      l
  in
  List.map (fun (mp, l) -> (mp, elems l)) struc
