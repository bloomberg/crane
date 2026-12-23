(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An action held as a value is held suspended.  See
    [suspended_actions.mli]. *)

open Names
module T = Core.Type
module E = Core.Expr

let resolve = Base.Type_util.resolve_meta
let erased_type = Base.Type_util.erased_by_extraction
let erased_arg = function E.Erased_value _ -> true | _ -> false

(* Whether [ty] is an action: a computation in a monad Crane runs where it is
   evaluated, not one kept as a tree. *)
let is_action ty =
  match Base.Type_util.type_monad ty with Some m -> not (Base.Table.is_monad_reified m) | None -> false

(* An inductive whose constructors are performed where they are written: a
   mapping gives it no C++ type (an event family, [itreeF]), so a value of it
   holds nothing, and its constructor's arguments are read by its text. *)
let performed ind =
  match Base.Table.find_custom_opt ind with Some text -> String.trim text = "" | None -> false

(* [a] and [b] are both the type of a performed inductive, the same one. *)
let same_performed a b =
  match (resolve a, resolve b) with
  | T.Global_app {head = h; _}, T.Global_app {head = h'; _} -> GlobRef.CanOrd.equal h h' && performed h
  | _ -> false

(* {1 The two readings of a type}

   Both are idempotent, so a type read from a table a former pass over
   another unit already rewrote is read the same. *)

(* [ty] as the type of a value: of a binder, a field, a type argument.  An
   action is [unit -> M A] there. *)
let rec value : 'p. unit:'p T.at -> 'p T.at -> 'p T.at =
 fun ~unit ty ->
  if is_action ty then T.Arrow {parameter = unit; result = result ~unit ty} else result ~unit ty

(* [ty] as the type of what evaluating a term gives: of a function's result,
   a definition.  An action is performed there. *)
and result : 'p. unit:'p T.at -> 'p T.at -> 'p T.at =
 fun ~unit ty ->
  match resolve ty with
  | T.Arrow {parameter; result = r} ->
    T.Arrow {parameter = (if erased_type parameter then parameter else value ~unit parameter); result = result ~unit r}
  | T.Global_app g ->
    let held = if performed g.head then result ~unit else argument ~unit in
    T.Global_app {g with type_arguments = List.map held g.type_arguments}
  | T.Forall q -> T.Forall {q with body = result ~unit q.body}
  | T.Boxed_quantifier q -> T.Boxed_quantifier {q with body = result ~unit q.body}
  | t -> t

(* A type argument.  A monad given as the constructor it is ([itree E _], the
   carrier of a higher-kinded parameter), its answer the hole, is suspended
   too: code written over any monad holds its actions as values, passes them
   and performs them only by binding them. *)
and argument : 'p. unit:'p T.at -> 'p T.at -> 'p T.at = fun ~unit ty -> value ~unit ty

(* A monad given as the constructor it is. *)
let is_carrier ty =
  is_action ty
  &&
  match resolve ty with
  | T.Global_app {type_arguments = _ :: _ as l; _} -> (match resolve (CList.last l) with T.Unknown -> true | _ -> false)
  | _ -> false

(* [ty], a declared type already read as above, with each variable [j]
   standing for [f j].  An action one is instantiated at is a value to the
   declaration, suspended wherever it has the variable's type, its functions'
   results included, unless [runs j]: the declaration holds no value of [j].
   A constructor variable's application ([m A]) is as the constructor is. *)
let instantiate ~unit ?(runs = fun _ -> false) (f : int -> 'p T.at option) (ty : 'p T.at) : 'p T.at =
  let rec go t =
    match resolve t with
    | T.Variable {variable = j; _} as t -> ( match f j with Some u -> (if runs j then result else argument) ~unit u | None -> t )
    | T.Variable_app {head = j; arguments} as t -> (
      let arguments = List.map go arguments in
      match (f j, t) with
      | Some u, _ ->
        let applied = Base.Core_util.apply_core_type u arguments in
        (if runs j then result else argument) ~unit applied
      | None, _ -> T.Variable_app {head = j; arguments} )
    | T.Arrow {parameter; result} -> T.Arrow {parameter = go parameter; result = go result}
    | T.Global_app g -> T.Global_app {g with type_arguments = List.map go g.type_arguments}
    | T.Forall q -> T.Forall {q with body = go q.body}
    | T.Boxed_quantifier q -> T.Boxed_quantifier {q with body = go q.body}
    | t -> t
  in
  go ty

(* A function type, spelled out, an alias of one expanded. *)
let arrow ty =
  match resolve (Base.Type_util.expand_core_fun_alias (resolve ty)) with
  | T.Arrow {parameter; result} -> Some (parameter, result)
  | _ -> None

(* The first domain of [ty] an argument is passed for, and what is past it. *)
let rec next ty =
  match arrow ty with
  | Some (p, r) when erased_type p -> next r
  | a -> a

(* [ty] is a suspended action. *)
let is_suspended ty =
  match arrow ty with
  | Some (p, r) -> (
    is_action r && match resolve p with T.Global_app {head; _} -> Base.Table.is_suspension_type head | _ -> false )
  | None -> false

(* Whether a term of type [from] has to be rewritten to be one of type
   [into]: somewhere an action is performed by the one, and suspended in the
   other. *)
let rec differs from into =
  if is_action from then is_suspended into
  else if is_action into then is_suspended from
  else
    match (next from, next into) with
    | Some (p, r), Some (p', r') -> differs p p' || differs r r'
    | _ -> false

(* The annotation [ty], as read where a term of type [expected] goes:
   [expected] says which of its actions are suspended, [ty] everything else.
   What [expected] does not say is read as [default] reads it. *)
let rec like ~unit default expected ty =
  if is_action ty then
    if is_suspended expected then value ~unit ty else if is_action expected then result ~unit ty else default ty
  else
    match resolve ty with
    | T.Arrow {parameter; result = r} when erased_type parameter ->
      let expected = match arrow expected with Some (p, e) when erased_type p -> e | _ -> expected in
      T.Arrow {parameter; result = like ~unit (result ~unit) expected r}
    | T.Arrow {parameter; result = r} -> (
      match next expected with
      | Some (p, e) ->
        T.Arrow {parameter = like ~unit (value ~unit) p parameter; result = like ~unit (result ~unit) e r}
      | None -> default ty )
    | _ -> default ty

(* {1 Globals} *)

(* Whether the C++ of [r]'s own actions is written by hand: a mapping's text
   performs the action it is given where it names it. *)
let foreign r = Base.Table.is_any_custom r

(* The type of field [ty] of the inductive [ind] -- its constructor's
   argument and its projection's result.  A class's method is called, so a
   method that is an action is performed at each call. *)
let field ~unit ind ty =
  if foreign ind then ty else if Base.Table.is_typeclass ind then result ~unit ty else value ~unit ty

(* The declared type [ty] of [r]. *)
let declared ~unit r ty =
  if Base.Table.is_projection r then
    let ind = GlobRef.IndRef (fst (Base.Table.projection_info r)) in
    let rec go ty =
      match resolve ty with
      | T.Arrow {parameter; result} when erased_type parameter -> T.Arrow {parameter; result = go result}
      | T.Arrow {parameter; result = r} -> T.Arrow {parameter = result ~unit parameter; result = field ~unit ind r}
      | ty -> ty
    in
    go ty
  else if foreign r then
    match Base.Mapping_operation.performed_arguments r with
    | [] -> ty
    | performed ->
      (* The actions the text runs itself. *)
      let rec go i ty =
        match resolve ty with
        | T.Arrow {parameter; result} when erased_type parameter -> T.Arrow {parameter; result = go i result}
        | T.Arrow {parameter; result} ->
          T.Arrow
            { parameter = (if List.mem i performed then argument ~unit parameter else parameter);
              result = go (i + 1) result }
        | ty -> ty
      in
      go 0 ty
  else result ~unit ty

(* What a use of a global instantiates its scheme's variables at. *)
let solutions (u : _ Core.Global_use.at) j =
  match Core.Global_use.instantiation u with
  | None -> None
  | Some inst -> (
    match Core.Scheme.Var.of_tvar (Core.Scheme.Instantiation.scheme inst) j with
    | None -> None
    | Some v -> (
      match (Core.Scheme.Instantiation.slot inst v).solution with
      | Core.Scheme.Identity -> None
      | Core.Scheme.Type t -> Some t ) )

(* The variables of [ty], a mapped operation's type, that it names once, as
   what a function it takes returns ([mk_thread : (A -> B) -> A -> ..]) or as
   what it returns itself ([embed : U -> V]): the C++ calls the function and
   has nowhere to keep what it answers, or answers what it was given nothing
   to make of, so an action there is performed by the call.  A dictionary's
   type is no such place. *)
let only_answered ty =
  let answered t = match resolve (Base.Type_util.core_codomain t) with T.Variable {variable; _} -> Some variable | _ -> None in
  let domains = Base.Type_util.core_value_domains ty in
  let functions = List.filter (fun t -> match resolve t with T.Arrow _ -> true | _ -> false) domains in
  let rec occurrences j n t =
    match resolve t with
    | T.Variable {variable; _} -> if variable = j then n + 1 else n
    | T.Global_app {head; _} when Base.Table.is_typeclass head || Base.Table.has_no_spelling head -> n
    | T.Global_app {type_arguments = l; _} -> List.fold_left (occurrences j) n l
    | T.Variable_app {head; arguments} -> List.fold_left (occurrences j) (if head = j then n + 1 else n) arguments
    | T.Arrow {parameter; result} -> occurrences j (occurrences j n parameter) result
    | T.Forall {body; _} | T.Boxed_quantifier {body; _} -> occurrences j n body
    | _ -> n
  in
  List.filter (fun j -> occurrences j 0 ty = 1) (List.filter_map answered (ty :: functions))

(* A use of a global, its variables instantiated as the uses of its type are,
   and that type.  [carriers] are the monads its dictionaries are of. *)
let use ~unit ?(carriers = []) (u : _ Core.Global_use.at) =
  let solutions u j = match List.assoc_opt j carriers with Some _ as m -> m | None -> solutions u j in
  match Base.Table.find_extracted_type u.callee with
  | ty ->
    let runs =
      if foreign u.callee then
        let l = only_answered ty in
        (* The text of a mapping performs the actions of a monad it is given. *)
        fun j -> List.mem j l || Option.cata is_carrier false (solutions u j)
      else fun _ -> false
    in
    ( Core.Global_use.mapi_types
        (fun j -> (if runs j then result else argument) ~unit)
        (* A carrier the use leaves erased, a monad's record or dictionary says. *)
        (if foreign u.callee then u else Core.Global_use.observe (fun j -> List.assoc_opt j carriers) u),
      instantiate ~unit ~runs (solutions u) (declared ~unit u.callee ty) )
  | exception Not_found -> (Core.Global_use.map_types (argument ~unit) u, T.Unknown)

(* The types of the [n] arguments of the constructor [c] of a value of type
   [ty], those extraction erased dropped where the term has none. *)
let constructor_fields ~unit c ty n =
  match (c, resolve ty) with
  | GlobRef.ConstructRef (ind, _), T.Global_app {type_arguments; _} -> (
    match Base.Table.get_ctor_ip_types_opt c with
    | None -> None
    | Some all ->
      let all = List.map Core.Widen.type_ all in
      let kept = if List.length all = n then all else List.filter (fun t -> not (erased_type t)) all in
      if List.length kept <> n then None
      else
        let solution j = if j >= 1 then List.nth_opt type_arguments (j - 1) else None in
        Some (List.map (fun t -> instantiate ~unit ~runs:(fun _ -> performed (GlobRef.IndRef ind)) solution (field ~unit (GlobRef.IndRef ind) t)) kept) )
  | _ -> None

(* {1 Terms} *)

let known ty = match resolve ty with T.Unknown | T.Meta _ | T.Open _ | T.Hole _ -> false | _ -> true

type context = {
  unit : T.extracted;
  tt : unit -> E.extracted;
}

let is_tt = function
  | E.Construct {constructor; arguments = []; _} -> Base.Table.is_perform_constructor constructor
  | _ -> false

(* [a] suspended: [fun _ : unit => a], or [x] for [x tt]. *)
let suspend cx (a : E.extracted) : E.extracted =
  match a with
  | E.Apply {callee = E.Bound_variable _ as x; arguments = [u]} when is_tt u -> x
  | _ ->
    E.Lambda
      { parameter = Core.Binder_name.Generated (Id.of_string "u");
        parameter_type = cx.unit;
        body = Base.Core_util.ast_lift 1 a }

(* [e], the body of a lambda: an action it answers is suspended by a lambda
   of its own, not one more parameter. *)
let own_group = function
  | E.Lambda {parameter_type; _} as e when Base.Type_util.core_type_is_suspension parameter_type ->
    E.Lambda_group_barrier {value = e; occurrence = Core.Occurrence.fresh ()}
  | e -> e

(* The suspended [a] performed. *)
let perform cx (a : E.extracted) : E.extracted =
  match a with
  | E.Lambda {body; _} when not (Base.Core_util.ast_occurs 1 body) -> Base.Core_util.ast_pop body
  | E.Apply {callee; arguments} -> E.Apply {callee; arguments = arguments @ [cx.tt ()]}
  | _ -> E.Apply {callee = a; arguments = [cx.tt ()]}

let apply1 f x =
  match f with
  | E.Apply {callee; arguments} -> E.Apply {callee; arguments = arguments @ [x]}
  | f -> E.Apply {callee = f; arguments = [x]}

let is_dictionary ty =
  match resolve (Base.Type_util.core_codomain ty) with
  | T.Global_app {head; _} -> Base.Table.is_typeclass head
  | _ -> false

(* [e], of type [from], as a term of type [into].  A function is
   eta-expanded where the two disagree on what it takes or gives. *)
let rec convert cx from into (e : E.extracted) : E.extracted =
  if not (differs from into) then e
  (* An instance the runtime supplies, of a class that is its method's type
     ([MonadIter]), is a dictionary and no function of actions: its header
     says how they are held. *)
  else if (match e with E.Global u | E.Apply {callee = E.Global u; _} -> foreign u.callee && is_dictionary from | _ -> false) then e
  else if is_action from then suspend cx e
  else if is_action into then perform cx e
  else
    match (next from, next into) with
    | Some (p, r), Some (p', r') ->
      E.Lambda
        { parameter = Core.Binder_name.Generated (Id.of_string "_eta");
          parameter_type = p';
          body = convert cx r r' (apply1 (Base.Core_util.ast_lift 1 e) (convert cx p' p (E.fresh_rel 1))) }
    | _ -> e

(* The variable a mapped operation answers the action it is given at: [T] for
   the first argument of [bind : M T -> (T -> M U) -> M U]. *)
let answered_at ty =
  match Base.Type_util.core_value_domains ty with
  | d :: _ when is_action d -> (
    match resolve d with
    | T.Global_app {type_arguments = _ :: _ as l; _} -> (
      match resolve (CList.last l) with T.Variable {variable; _} -> Some variable | _ -> None )
    | _ -> None )
  | _ -> None

(* The monads the dictionaries among [arguments], passed to a definition of
   type [ty], are of.  A use leaves the carrier of [prog : Mon M -> M A] open
   ([M] is read off the dictionary), so the dictionary's own type says it. *)
let rec carriers ty = function
  | [] -> []
  | a :: l when erased_arg a -> carriers ty l
  | a :: l -> (
    match next ty with
    | None -> []
    | Some (p, r) ->
      let of_dictionary (d : T.extracted) =
        match (resolve p, resolve d) with
        | T.Global_app {head = c; type_arguments = formal; _}, T.Global_app {head = c'; type_arguments = given; _}
          when GlobRef.CanOrd.equal c c' && List.compare_lengths formal given = 0 ->
          List.concat
            (List.map2
               (fun f g -> match resolve f with T.Variable_app {head; _} when is_carrier g -> [(head, g)] | _ -> [])
               formal given)
        | _ -> []
      in
      let dictionary =
        match a with
        | E.Global u | E.Apply {callee = E.Global u; _} -> (
          match Base.Table.find_extracted_type u.callee with
          | t -> of_dictionary (Base.Type_util.core_codomain t)
          | exception Not_found -> [] )
        | _ -> []
      in
      dictionary @ carriers r l )

let rec infer cx env (e : E.extracted) : E.extracted * T.extracted =
  let unit = cx.unit in
  match e with
  | E.Bound_variable {index; _} -> (e, Option.default T.Unknown (List.nth_opt env (index - 1)))
  | E.Global u ->
    let u, ty = use ~unit u in
    (E.Global u, ty)
  | E.Apply {callee; arguments} ->
    let callee, ty =
      match callee with
      | E.Global u ->
        let carriers =
          match Base.Table.find_extracted_type u.callee with
          | ty when not (foreign u.callee) -> carriers ty arguments
          | _ -> []
          | exception Not_found -> []
        in
        let u, ty = use ~unit ~carriers (answering cx env u arguments) in
        (E.Global u, ty)
      | _ -> infer cx env callee
    in
    let rec go ty = function
      | [] -> ([], ty)
      | a :: l when erased_arg a ->
        let l, ty = go ty l in
        (a :: l, ty)
      | a :: l -> (
        match next ty with
        | Some (p, r) ->
          let a = check cx env p a in
          let l, ty = go r l in
          (a :: l, ty)
        | None ->
          let a, _ = infer cx env a in
          let l, _ = go T.Unknown l in
          (a :: l, T.Unknown) )
    in
    let arguments, ty = go ty arguments in
    (E.Apply {callee; arguments}, ty)
  | E.Lambda {parameter; parameter_type; body} ->
    let parameter_type = if erased_type parameter_type then parameter_type else value ~unit parameter_type in
    let body, r = infer cx (parameter_type :: env) body in
    let body = own_group body in
    (E.Lambda {parameter; parameter_type; body}, T.Arrow {parameter = parameter_type; result = r})
  | E.Let l ->
    let binder_type, value = bound cx env l.binder_type l.value in
    let body, ty = infer cx (binder_type :: env) l.body in
    (E.Let {l with binder_type; value; body}, ty)
  | E.Match m ->
    let of_branch (b : _ Core.Match.Branch.at) = if known b.result_type then Some (result ~unit b.result_type) else None in
    let ty = Option.default T.Unknown (List.find_map of_branch (Array.to_list m.branches)) in
    (matched cx env ty e, ty)
  | E.Fixpoint g ->
    let g, ty = group cx env g in
    (E.Fixpoint g, ty)
  | E.Cofixpoint g ->
    let g, ty = group cx env g in
    (E.Cofixpoint g, ty)
  | E.Construct c ->
    let arguments =
      match constructor_fields ~unit c.constructor c.result_type (List.length c.arguments) with
      | Some types -> List.map2 (check cx env) types c.arguments
      | None -> List.map (fun a -> fst (infer cx env a)) c.arguments
    in
    let result_type = result ~unit c.result_type in
    (E.Construct {c with result_type; arguments}, result_type)
  | E.Coerce c ->
    (* An action crossing into a type that is not one is stored there, and
       read back from there, as the value it is. *)
    let read = if is_action c.source_type && is_action c.target_type then result ~unit else argument ~unit in
    let source_type = read c.source_type and target_type = read c.target_type in
    (E.Coerce {c with source_type; target_type; value = check cx env source_type c.value}, target_type)
  | E.Boxed_value b ->
    let value, ty = infer cx env b.value in
    (E.Boxed_value {b with value}, ty)
  | E.Lambda_group_barrier b ->
    let value, ty = infer cx env b.value in
    (E.Lambda_group_barrier {b with value}, ty)
  | E.Type_lambda {quantifier = q; body} ->
    let q = {q with body = result ~unit q.body} in
    (E.Type_lambda {quantifier = q; body = check cx env (Base.Core_util.open_type_lambda q) body}, T.Forall q)
  | E.Instantiate i ->
    let value, ty = infer cx env i.value in
    let type_argument = argument ~unit i.type_argument in
    let ty = Option.default T.Unknown (Base.Core_util.open_forall type_argument (resolve ty)) in
    (E.Instantiate {i with value; type_argument}, ty)
  | E.Persistent_array {elements; default} ->
    let default, ty = infer cx env default in
    let held = argument ~unit ty in
    ( E.Persistent_array
        {elements = Array.map (check cx env held) elements; default = convert cx ty held default},
      T.Unknown )
  | E.Tuple l -> (E.Tuple (List.map (fun a -> fst (infer cx env a)) l), T.Unknown)
  | ( E.Runtime_error _ | E.Erased_value _ | E.Axiom_value _ | E.UInt63 _ | E.Numeral _ | E.Float64 _ | E.String _ ) as e ->
    (e, T.Unknown)

(* The use [u] of a mapped operation, applied to [arguments], instantiated at
   what its action answers, where that is a function answering an action:
   [bind (gen a) k], [gen : A -> M (nat -> A)] at [A := M B], answers one that
   gives the action suspended, where the type [k] was written at,
   [nat -> M B], reads as one that performs it.  A use inference left open is
   instantiated so too. *)
and answering cx env (u : _ Core.Global_use.at) arguments =
  let rec last t = match next t with Some (_, r) -> last r | None -> t in
  let written = solutions u in
  match (try answered_at (Base.Table.find_extracted_type u.callee) with Not_found -> None) with
  | Some j
    when foreign u.callee
         && ( match written j with
            | Some t -> not (known t) || (Option.has_some (next t) && is_action (last t))
            | None -> false ) -> (
    match List.find_opt (fun a -> not (erased_arg a)) arguments with
    | None -> u
    | Some action -> (
      match resolve (snd (infer cx env action)) with
      | T.Global_app {type_arguments = _ :: _ as l; _} as t when is_action t ->
        let found = CList.last l in
        let written = Option.get (written j) in
        if known found && ((not (known written)) || differs found (argument ~unit:cx.unit written)) then
          Core.Global_use.mapi_types (fun i t -> if i = j then found else t) u
        else u
      | _ -> u ) )
  | _ -> u

(* [e] as a term of type [expected]. *)
and check cx env expected (e : E.extracted) : E.extracted =
  let unit = cx.unit in
  match e with
  | E.Lambda {parameter; parameter_type; body} when erased_type parameter_type ->
    let expected = match arrow expected with Some (p, r) when erased_type p -> r | _ -> expected in
    E.Lambda {parameter; parameter_type; body = check cx (parameter_type :: env) expected body}
  | E.Lambda {parameter; parameter_type; body} -> (
    match next expected with
    | Some (p, r) ->
      let parameter_type = if known parameter_type then like ~unit (value ~unit) p parameter_type else p in
      E.Lambda {parameter; parameter_type; body = own_group (check cx (parameter_type :: env) r body)}
    | None -> fst (infer cx env e) )
  (* A let or a match that is an action is suspended whole. *)
  | E.Let l when not (is_suspended expected) ->
    let binder_type, value = bound cx env l.binder_type l.value in
    E.Let {l with binder_type; value; body = check cx (binder_type :: env) expected l.body}
  | E.Match _ when not (is_suspended expected) -> matched cx env expected e
  | E.Lambda_group_barrier b -> E.Lambda_group_barrier {b with value = check cx env expected b.value}
  (* A constructor performed where it is written ([RetF], [TauF]) is read at
     the type of the slot that holds it: its own type cannot say which of
     its arguments is an answer, held as a value, and which a tree, performed
     ([itreeF E R T]: [R] the one, [T] the other). *)
  | E.Construct c when same_performed c.result_type expected ->
    let e, ty = infer cx env (E.Construct {c with result_type = expected}) in
    convert cx ty expected e
  | E.Runtime_error _ | E.Erased_value _ | E.Axiom_value _ -> e
  | e ->
    let e, ty = infer cx env e in
    convert cx ty expected e

(* The match [e], each branch as a term of type [expected]. *)
and matched cx env expected (e : E.extracted) : E.extracted =
  let unit = cx.unit in
  match e with
  | E.Match m ->
    let scrutinee_type = result ~unit m.scrutinee_type in
    let scrutinee, _ = infer cx env m.scrutinee in
    let held ty = if erased_type ty then ty else value ~unit ty in
    let branch (b : _ Core.Match.Branch.at) =
      let fields =
        match b.pattern with
        | Core.Pattern.Constructor {constructor; _} ->
          constructor_fields ~unit constructor m.scrutinee_type (List.length b.binders)
        | _ -> None
      in
      let binders =
        match fields with
        | Some fields ->
          List.map2 (fun field (id, ty) -> (id, if erased_type ty then ty else like ~unit held field ty)) fields b.binders
        | None -> List.map (fun (id, ty) -> (id, held ty)) b.binders
      in
      let env = List.fold_left (fun env (_, ty) -> ty :: env) env binders in
      { b with
        Core.Match.Branch.binders;
        result_type = like ~unit (result ~unit) expected b.result_type;
        body = (if known expected then check cx env expected b.body else fst (infer cx env b.body)) }
    in
    E.Match {m with scrutinee_type; scrutinee; branches = Array.map branch m.branches}
  | e -> fst (infer cx env e)

(* The binder of a let or a member, and what it is bound to. *)
and bound cx env ty e =
  if known ty then
    let ty = value ~unit:cx.unit ty in
    (ty, check cx env ty e)
  else
    let e, found = infer cx env e in
    let held = value ~unit:cx.unit found in
    ((if differs found held then held else ty), convert cx found held e)

and group cx env (g : _ Core.Recursion.Group.at) =
  let members =
    Array.map
      (fun (m : _ Core.Recursion.Member.at) -> {m with Core.Recursion.Member.type_ = result ~unit:cx.unit m.type_})
      g.members
  in
  let env = Array.fold_left (fun env (m : _ Core.Recursion.Member.at) -> m.Core.Recursion.Member.type_ :: env) env members in
  let members =
    Array.map
      (fun (m : _ Core.Recursion.Member.at) ->
        {m with Core.Recursion.Member.body = check cx env m.type_ m.body})
      members
  in
  (Core.Recursion.Group.make ~selected:g.selected members g.occurrence, members.(g.selected).type_)

(* {1 Declarations} *)

(* A record's fields are listed beside its constructor's arguments. *)
let kind ~unit kn (k : Core.Inductive.Kind.t) : Core.Inductive.Kind.t =
  let fields = List.map (fun (f : Core.Record.Field.t) -> {f with type_ = field ~unit (GlobRef.IndRef (kn, 0)) f.type_}) in
  match k with
  | Core.Inductive.Kind.Record l -> Core.Inductive.Kind.Record (fields l)
  | Core.Inductive.Kind.Type_class l -> Core.Inductive.Kind.Type_class (fields l)
  | Core.Inductive.Kind.Inductive | Core.Inductive.Kind.Coinductive -> k

let inductive ~unit kn (d : Core.Inductive.t) : Core.Inductive.t =
  let packet i (p : Core.Inductive.Packet.t) =
    let field = field ~unit (GlobRef.IndRef (kn, i)) in
    {p with constructor_argument_types = Array.map (List.map field) p.constructor_argument_types}
  in
  {d with kind = kind ~unit kn d.kind; packets = Array.mapi packet d.packets}

let unit_type u = T.Global_app {head = u; type_arguments = []; index_arguments = []}

let structure (s : Core.Program.extracted) : Core.Program.extracted =
  match Base.Table.suspension () with
  | Some (u, tt_ref) when Base.Table.runs_actions () ->
    let unit = unit_type u and frozen_unit = unit_type u in
    let tt () =
      E.Construct {result_type = unit; constructor = tt_ref; arguments = []; occurrence = Core.Occurrence.fresh ()}
    in
    let cx = {unit; tt} in
    let definition r ty b =
      let ty = declared ~unit r ty in
      (ty, check cx [] ty b)
    in
    let decl = function
      | Core.Decl.Inductive d -> Core.Decl.Inductive {d with definition = inductive ~unit:frozen_unit d.entity d.definition}
      | Core.Decl.Type_alias a -> Core.Decl.Type_alias {a with body = result ~unit a.body}
      | Core.Decl.Value v ->
        let type_, body = definition v.entity v.type_ v.body in
        Core.Decl.Value {v with type_; body}
      | Core.Decl.Recursive_group defs ->
        Core.Decl.Recursive_group
          (Core.Nonempty.map
             (fun (d : _ Core.Recursion.Definition.at) ->
               let type_, body = definition d.entity d.type_ d.body in
               {d with type_; body} )
             defs )
    in
    let spec = function
      | Core.Signature.Declaration.Value v ->
        Core.Signature.Declaration.Value {v with type_ = declared ~unit v.entity v.type_}
      | Core.Signature.Declaration.Type t -> Core.Signature.Declaration.Type {t with body = Option.map (result ~unit) t.body}
      | Core.Signature.Declaration.Inductive d ->
        Core.Signature.Declaration.Inductive {d with definition = inductive ~unit:frozen_unit d.entity d.definition}
    in
    let s = Modutil.map_struct ~spec ~with_type:(result ~unit) decl s in
    Base.Table.retype_declarations
      { global = (fun r ty -> declared ~unit:(unit_type u) r ty);
        alias = result ~unit:frozen_unit;
        inductive = inductive ~unit:frozen_unit;
        kind = kind ~unit:frozen_unit };
    s
  | _ -> s
