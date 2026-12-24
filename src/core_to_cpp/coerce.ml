(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Coercions between representations: boxing into and recovering out of
    [std::any], and adapting a function value to the slot it goes into --
    [crane_erase_fn], eta-expansion, currying to an expected arity, the
    adapter lambdas these build. *)

open Base.Common
open Names
open Util
open Lowering_state
open Base.Type_util
open Core_plan.Query

(** Whether a position has stated a type concrete enough to recover a box into.
    A slot spelled [std::any] wants the box as it stands, and one still spelled
    as a template parameter has not been stated at all: an [any_cast] there
    would be a guess about an instantiation this site cannot see. *)
let states_unboxed_target into = not (Cpp_ir.Types.prints_as_any into || contains_tvar into)

(** What {!decide} asks of the context: to unfold an alias, and whether a
    type is a box or spelled as one once aliases are followed. *)
type aliases = {
  unfold : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t;
  boxed_source : Cpp_ir.Lowered.Type.t -> bool;
  spells_as_any : Cpp_ir.Lowered.Type.t -> bool;
}

(** The aliases of the unit being lowered. *)
let aliases_in cx =
  (* A mapped inductive of no arguments is the C++ type its mapping names:
     [positive] and [N] mapped to [unsigned int] are one type. *)
  let scope = Lowering_state.get_current_type_vars cx in
  let hkt = Lowering_state.hkt_resolutions cx in
  let mapped (t : Cpp_ir.Lowered.Type.t) : Cpp_ir.Lowered.Type.t =
    match t with
    (* A variable standing for an instance's associated type is that type,
       as the body will be rewritten to say. *)
    | Variable (Index (i, _)) when List.mem_assoc i hkt -> List.assoc i hkt
    (* A member of a known instance naming one of its class's promoted
       variables is the alias the instance's struct declares for it:
       [nat_monoid::car] is [uint64_t], what a call of [msum<nat_monoid>]
       returns. *)
    | Member ((Entity_application (g, _, _) | In_namespace (_, Entity_application (g, _, _))), v) -> (
      let bindings = Unit_plan.Context.instance_promoted_types_of (Lowering_state.unit_context cx) g in
      match List.find_opt (fun (n, _) -> Id.equal n v) bindings with
      | Some (_, core_ty) -> Types.cpp_of_core cx (empty_env ()) core_ty
      | None -> t )
    | Entity_application (g, [], _) when Base.Table.is_custom g -> (
      match Base.Table.find_custom_opt g with Some text -> External (text, []) | None -> t )
    (* A typed mapping whose C++ type is one of its components is that
       component: [sig A P] is [A], as [exist x h] is [x]. *)
    | Entity_application (g, xs, _) when Base.Mapping_plan.is_type_head g -> (
      let plan = Base.Mapping_plan.find g in
      match plan.canonical with Parameter _ -> Base.Mapping_plan.cpp_type plan xs | _ -> t )
    (* A variable written by its index alone is the one the scope names
       at that index. *)
    | Variable (Index (i, None)) when i >= 1 -> (
      match List.nth_opt scope (i - 1) with Some n -> Variable (Index (i, Some n)) | None -> t )
    | t -> t
  in
  { unfold = (fun t -> mapped (Types.unfold_cpp_typedef cx (empty_env ()) (strip_cpp_ref_const t)));
    boxed_source = Erasure.is_boxed_source cx;
    spells_as_any = Erasure.spells_as_any cx }

(** No aliases followed: the types as written. *)
let as_written =
  { unfold = strip_cpp_ref_const;
    boxed_source = Cpp_ir.Types.is_box;
    spells_as_any = Cpp_ir.Types.prints_as_any }

(** Whether [t] holds a type resolution has still to decide: an opaque one
    says nothing a coercion could act on. *)
let has_obligation = Cpp_ir.Types.exists (fun (t : Cpp_ir.Lowered.Type.t) -> match t with Obligation _ -> true | _ -> false)

(** [t] with its aliases unfolded and its spelling normalised: a type
    variable by the name C++ knows it under, an inductive without the
    namespace it is qualified by. *)
let normal al t =
  let rec spelled (t : Cpp_ir.Lowered.Type.t) : Cpp_ir.Lowered.Type.t =
    match t with
    | Variable (Index (_, Some n)) -> Variable (Named n)
    | Variable (Index (i, None)) -> Variable (Named (Cpp_ir.Type.positional_id i))
    | Const t | Reference (_, t) -> spelled t
    | In_namespace (g, (Entity_application (g', _, _) as t')) when GlobRef.CanOrd.equal g g' -> spelled t'
    (* A custom type whose template is one of its arguments is that
       argument: an erased [itree E R], written [%t1], is [R]. *)
    | Entity_application (g, xs, _) -> (
      match Base.Type_util.spelled_as_argument g with
      | Some k when k < List.length xs -> spelled (List.nth xs k)
      | _ -> t )
    | t -> t
  in
  let rec bare (t : Cpp_ir.Lowered.Type.t) = match t with Const t | Reference (_, t) -> bare t | t -> t in
  (* An alias may unfold to another alias, or to a qualified one. *)
  let rec unfolded n t =
    let t' = spelled (al.unfold (bare t)) in
    if n = 0 || t' = t then t' else unfolded (n - 1) t'
  in
  Cpp_ir.Types.map (unfolded 8) t

(** The function type [Function (dom, cod)] of the global [r] as the name
    [r] has it: its parameters in one group, its result as the
    declaration spells it -- a type variable instantiated at a function
    type is spelled as the values of that type are, flat. *)
let name_arrows dom cod = Cpp_ir.Arrows.of_type (Function (dom, cod))

(** [a] with every leaf {!normal}: a closure's parameters as the values
    they take, whatever reference they are declared through. *)
let normal_arrows al (a : Cpp_ir.Lowered.Arrows.t) : Cpp_ir.Lowered.Arrows.t =
  let groups = List.map (List.map (normal al)) a.groups and result = normal al a.result in
  (* A result an alias spelled as a function continues the chain. *)
  match Cpp_ir.Arrows.of_type result with
  | Some r -> {groups = groups @ r.groups; result = r.result}
  | None -> {groups; result}

(** Whether C++ converts between no two instantiations of [g]: a mapped type
    other than the pair.  A generated inductive has a converting
    constructor, and [std::pair] converts element by element. *)
let opaque_head g = Base.Table.is_custom g && not (is_prod_global g)

(** Whether a value of type [t] is not converted to another instantiation
    of its type by C++: a mapped type {!opaque_head} names, a pointer. *)
let rec keeps_instantiation (t : Cpp_ir.Lowered.Type.t) =
  match t with
  | Const t | Reference (_, t) | In_namespace (_, t) -> keeps_instantiation t
  | Entity_application (g, _, _) | Foreign {custom = g; _} -> opaque_head g
  | Shared_pointer _ | Pointer _ -> true
  | _ -> false

(** [crossing_index_plan ~deduced ~from ~into]: a value built at [from] read at
    [into] across a coercion extraction recorded, where the two are one type
    but for the element a type index decides: [into] names a type variable
    where [from] has the type a match refined it to ([Ret 1 : itree E nat]
    returned by a handler declared [AE ~> itree E] at its index [T1]), or
    [from] has the box where [into] has a concrete type (a call of a
    function whose undeducible index was erased, [itree E std::any], read
    at [itree E nat]).  Either way the index is one type at every
    instantiation the value is reached at, which C++ does not know;
    [crane_convert] carries the value across ([crane_cast_to] for a carrier
    whose element is the index): the identity at the instantiation the
    index names, a box or a cast where one side erased it.  Only where C++
    would not convert by itself: the value itself where the position
    deduces its type ([deduced]), and inside a type where some place the
    two differ is inside a mapped type ([std::shared_ptr<ITree<T>>]), not
    only inside generated inductives and pairs. *)
let crossing_index_plan ~deduced ~(from : Cpp_ir.Lowered.Type.t) ~(into : Cpp_ir.Lowered.Type.t) :
    Cpp_ir.Lowered.Coercion.plan option =
  let closed t = not (contains_tvar t || Cpp_ir.Types.exists Cpp_ir.Types.prints_as_any t) in
  let needed = ref false in
  (* One type but where [into] has a variable and [from] a closed type, or
     [from] a box and [into] a closed type; [under] says whether the place
     is inside a head C++ converts no instantiation of. *)
  let rec fits ~under (f : Cpp_ir.Lowered.Type.t) (i : Cpp_ir.Lowered.Type.t) =
    let differs ok = if ok && under then needed := true; ok in
    f = i
    ||
    match (f, i) with
    | _, Variable _ -> differs (closed f)
    | _ when Cpp_ir.Types.prints_as_any f -> differs (closed i)
    (* An event family applied to the erased index is the family. *)
    | Apply (h, xs), _ when List.for_all Cpp_ir.Types.prints_as_any xs -> fits ~under h i
    | _, Apply (h, ys) when List.for_all Cpp_ir.Types.prints_as_any ys -> fits ~under f h
    (* Only the arguments the spelling of [r] writes: what stands in a
       position it does not write is not in the C++ type. *)
    | Entity_application (r, xs, _), Entity_application (r', ys, _) ->
      let written = Base.Type_util.type_arg_is_written r in
      let keep l = List.filteri (fun k _ -> written k) l in
      GlobRef.CanOrd.equal r r' && all ~under:(under || opaque_head r) (keep xs) (keep ys)
    | Foreign a, Foreign b -> GlobRef.CanOrd.equal a.custom b.custom && all ~under:(under || opaque_head a.custom) a.types b.types
    | Named (n, xs), Named (n', ys) -> Id.equal n n' && all ~under xs ys
    | External (n, xs), External (n', ys) -> String.equal n n' && all ~under:true xs ys
    | Variant (k, xs), Variant (k', ys) -> k = k' && all ~under:true xs ys
    | Shared_pointer f, Shared_pointer i | Pointer f, Pointer i -> fits ~under:true f i
    | In_namespace (g, f), In_namespace (g', i) -> GlobRef.CanOrd.equal g g' && fits ~under f i
    | _ -> false
  and all ~under xs ys = List.compare_lengths xs ys = 0 && List.for_all2 (fits ~under) xs ys in
  let from = strip_cpp_ref_const from and into = strip_cpp_ref_const into in
  match (from, into) with
  | Function _, _ | _, Function _ -> None
  | _ when from = into || Cpp_ir.Types.prints_as_any from || Cpp_ir.Types.prints_as_any into -> None
  (* The value itself at the variable, where the position deduces its type
     ([itree_ret(%a0)]): nothing converts it later.  Anywhere else C++
     converts it to the variable by itself. *)
  | _, Variable _ when deduced && closed from -> Some (Convert_to into)
  | _ when fits ~under:false from into && !needed -> Some (Convert_to into)
  | _ -> None

(** [decide_with aliases from into]: how a value of type [from] is adapted to
    a slot of type [into], or [None] where it fits as it is.  A total function
    of the two types; [aliases] only unfolds them.  The first row that matches
    answers. *)
let decide_with al (from : Cpp_ir.Lowered.Value_type.t) (into : Cpp_ir.Lowered.Slot_type.t) :
    Cpp_ir.Lowered.Coercion.decision option =
  let callable : Cpp_ir.Lowered.Value_type.t -> Cpp_ir.Lowered.Arrows.t option = function
    | Typed t -> Cpp_ir.Arrows.of_type (normal al t)
    | Closure a | Function_name (_, a) -> Some (normal_arrows al a)
    | Never | Deduced _ -> None
  in
  (* A generic lambda is a callable with no signature to read. *)
  let function_value = Option.has_some (callable from) || from = Deduced Generic_lambda in
  match (from, into) with
  | _, (Free | Forwarded | View _ | Join | Exactly Void) | Never, _ -> None
  | (Closure _ | Function_name _), Template_parameter t -> Some (Name t)
  | (Typed _ | Deduced _), Template_parameter _ -> None
  | _, Exactly into -> (
    let undecided = has_obligation into in
    let written = strip_cpp_ref_const into in
    let into = normal al into in
    let source = match from with Typed t -> Some (normal al t) | _ -> None in
    let classified = Erasure.classify_with ~boxed_source:al.boxed_source source in
    (* Erased on both sides, a domain needs no adapter between them. *)
    let same_domain =
      match (callable from, Cpp_ir.Arrows.of_type into) with
      | Some {groups = d :: _; _}, Some {groups = d' :: _; _} ->
        List.compare_lengths d d' = 0
        && List.for_all2
             (fun a b -> cpp_ty_eq a b || a = b || (Cpp_ir.Types.prints_as_any a && Cpp_ir.Types.prints_as_any b))
             d d'
      | _ -> false
    in
    match (source, classified) with
    | Some t, _ when cpp_ty_eq t into || t = into -> None
    | _, `Boxed when al.spells_as_any written -> None
    (* A type an alias resolves to a box is a box only by that alias; one
       the slot leaves undecided is not read out of it. *)
    | Some t, `Boxed when undecided && not (Cpp_ir.Types.is_box t) -> None
    | _, `Boxed -> (
      match Cpp_passes.Erasure.erased_list_shape into with
      | Some (g, shape) when Base.Table.is_custom g -> Some (Unbox (To shape))
      | Some (_, shape) -> Some (Unbox (List (into, shape)))
      | None -> Some (Unbox (To into)) )
    | _, `Opaque -> None
    | _ when Cpp_ir.Types.is_box into || ((not undecided) && al.spells_as_any written) -> Some (Box (if function_value then Some Boxed_whole else None))
    | _ when function_value && erased_domain_fun_ty into -> (
      match into with Function (_, cod) -> Some (Erase (At_signature cod)) | _ -> None )
    | _ -> (
      match (callable from, Cpp_ir.Arrows.of_type into) with
      | Some a, Some b
        when Cpp_ir.Types.prints_as_any a.result
             && (not (has_obligation a.result))
             && not (Cpp_ir.Types.prints_as_any b.result) ->
        Some (Recover (a, b))
      (* A template's name is no value: one whose signature keeps a part
         only its instantiation decides is named through an adapter. *)
      | Some a, Some _ when (match from with Function_name _ -> has_obligation (Cpp_ir.Arrows.to_type a) | _ -> false) ->
        Option.map (fun b -> Cpp_ir.Coercion.Eta {declared = a; into = b}) (Cpp_ir.Arrows.of_type into)
      (* Nor is the name of a function taking a callable: such a parameter
         is a deduced [F&&], which makes the function a template
         ({!eta_global_plan}). *)
      | Some ({groups = d :: _; _} as a), Some b
        when (match from with Function_name _ -> true | _ -> false)
             && List.exists
                  (fun t ->
                    match strip_cpp_ref_const t with
                    | Polymorphic_callable _ -> true
                    | t -> Option.has_some (Cpp_ir.Arrows.of_type t) )
                  d ->
        Some (Eta {declared = a; into = b})
      | Some a, Some b when Cpp_ir.Arrows.equal a b || (same_domain && Cpp_ir.Arrows.same_function a b && List.length a.groups = List.length b.groups) -> None
      | Some a, Some b when Cpp_ir.Arrows.same_function a b -> (
        match from with
        | Function_name _ -> Some (Eta {declared = a; into = b})
        | _ -> Some (Regroup (a, b)) )
      | Some _, _ -> None
      | None, _ -> (
        match source with
        | Some t when has_obligation t || has_obligation into || Cpp_ir.Types.prints_as_any into -> None
        | Some t when Cpp_ir.Types.same_arrows t into -> Some (Convert into)
        | Some (Shared_pointer t) when cpp_ty_eq t into -> Some (Convert into)
        | Some t when (match into with Shared_pointer t' -> cpp_ty_eq t t' | _ -> false) -> Some (Convert into)
        (* A carrier reaching one at an erased element: converted element by
           element ({!convert_carrier_arg}). *)
        | Some (Apply (h, xs))
          when (match into with
                | Apply (h', ys) ->
                  h = h' && List.compare_lengths xs ys = 0 && List.exists Cpp_ir.Types.prints_as_any ys
                  && not (List.for_all Cpp_ir.Types.prints_as_any xs)
                | _ -> false) ->
          Some (Convert into)
        | Some _ | None -> None ) ) )

(** Whether C++ performs [p] on a value of type [from] by itself, so that
    a value left without it is still well-formed: a box of a value that is
    no callable (the box's converting constructor), and the erasure of a
    callable whose domain is erased already or which is generic (the
    [crane::fn] at the erased signature takes it as it is). *)
let implicit ?(al = as_written) (from : Cpp_ir.Lowered.Value_type.t) : Cpp_ir.Lowered.Coercion.decision -> bool = function
  | Box None -> true
  | Erase _ -> (
    match from with
    | Deduced Generic_lambda -> true
    | Typed t -> (
      match Cpp_ir.Arrows.of_type (normal al t) with
      | Some {groups = d :: _; _} -> List.for_all Cpp_ir.Types.prints_as_any d
      | _ -> false )
    | Closure {groups = d :: _; _} | Function_name (_, {groups = d :: _; _}) -> List.for_all Cpp_ir.Types.prints_as_any d
    | _ -> false )
  | _ -> false

(** {!decide_with} the aliases of the unit being lowered. *)
let decide cx from into = decide_with (aliases_in cx) from into

(** Whether [from] and the slot [into] are types no plan relates, where
    {!decide} finds no plan: neither a box nor opaque, and not one type, nor
    one callable grouped otherwise.  For diagnostics: such a pair is a type
    synthesised wrong, or a value C++ converts by itself. *)
let unrelated cx (from : Cpp_ir.Lowered.Value_type.t) (into : Cpp_ir.Lowered.Slot_type.t) =
  let al = aliases_in cx in
  let undecided (t : Cpp_ir.Lowered.Type.t) =
    has_obligation t || Cpp_ir.Types.prints_as_any t || al.boxed_source t || t = Auto
    ||
    (* An instance standing where a type does is its carrier: of one the
       runtime supplies ([Monad_itree]'s [m]), its header says what that is;
       of one Crane generates ([Functor_itree]), its struct. *)
    match t with
    | Entity_application ((GlobRef.ConstRef _ as r), _, _) ->
      Base.Mapping_operation.is_operation_head r || Base.Table.builds_instance r
    | _ -> false
  in
  (* Equal where both decide: an erased or undecided part on either side
     says nothing the other could contradict.  [auto] is a type C++ deduces
     -- a closure's result its body does not write -- so it too says
     nothing. *)
  let rec agree (a : Cpp_ir.Lowered.Type.t) (b : Cpp_ir.Lowered.Type.t) =
    undecided a || undecided b || cpp_ty_eq a b || a = b
    ||
    match (a, b) with
    (* Only the arguments the spelling of [g] writes: what stands in a
       position it does not write is not in the C++ type. *)
    | Entity_application (g, xs, _), Entity_application (g', ys, _) when GlobRef.CanOrd.equal g g' ->
      let written = Base.Type_util.type_arg_is_written g in
      let keep l = List.filteri (fun i _ -> written i) l in
      all (keep xs) (keep ys)
    (* A typed-mapped type is the C++ type its mapping spells: [sig A P] is
       [A]. *)
    | Entity_application (g, xs, _), _ when Base.Mapping_plan.is_type_head g ->
      agree (Base.Mapping_plan.cpp_type (Base.Mapping_plan.find g) xs) b
    | _, Entity_application (g, ys, _) when Base.Mapping_plan.is_type_head g ->
      agree a (Base.Mapping_plan.cpp_type (Base.Mapping_plan.find g) ys)
    | Named (x, xs), Named (y, ys) -> Id.equal x y && all xs ys
    | External (x, xs), External (y, ys) -> String.equal x y && all xs ys
    | Function (d, c), Function (d', c') -> all d d' && agree c c'
    | Shared_pointer a, Shared_pointer b | Pointer a, Pointer b -> agree a b
    | Variant (k, xs), Variant (k', ys) -> k = k' && all xs ys
    | Foreign f, Foreign f' -> GlobRef.CanOrd.equal f.custom f'.custom && all f.types f'.types
    | Apply (f, xs), Apply (g, ys) -> agree f g && all xs ys
    (* A promoted variable's alias is the member of the instance it was
       promoted from, spelled from inside the instance. *)
    | Promoted_member x, Member (Instance _, y) | Member (Instance _, y), Promoted_member x -> Id.equal x y
    | _ -> false
  and all xs ys = List.compare_lengths xs ys = 0 && List.for_all2 agree xs ys in
  let curried_agree a b =
    let (d, r) = Cpp_ir.Arrows.curried a and (d', r') = Cpp_ir.Arrows.curried b in
    all d d' && agree r r'
  in
  match (from, into) with
  | Typed t, Exactly t' ->
    let t = normal al t and t' = normal al t' in
    t' <> Void && not (agree t t')
  | (Closure a | Function_name (_, a)), Exactly t' -> (
    match Cpp_ir.Arrows.of_type (normal al t') with
    | Some b -> not (curried_agree (normal_arrows al a) b)
    | None -> not (undecided (normal al t')) )
  | _ -> false

(** The boundary shadow check, fatal under [CRANE_CHECK_IR]: [after], what
    the adapter named [adapter] built from [before] for a slot of type
    [into], held to what {!decide} plans for a value of type [from] there
    ([kind] names what was built).  An adapter that built nothing is not
    compared: its caller may adapt the value otherwise; nor is one whose
    value or slot states no type {!decide} reads. *)
let shadow ?(al = as_written) ~adapter ~kind (from : Cpp_ir.Lowered.Value_type.t) (into : Cpp_ir.Lowered.Slot_type.t)
    ~(before : Cpp_ir.Lowered.Expr.t) (after : Cpp_ir.Lowered.Expr.t) =
  (* An adapter may rebuild what it was given unchanged. *)
  if Base.Probe.checking () && after != before && after <> before then begin
    let planned = Option.map Cpp_ir.Coercion.decision_name (decide_with al from into) in
    let agrees = match planned with Some p -> List.mem p kind | None -> List.mem "none" kind in
    let variables = function
      | Cpp_ir.Grammar.Slot_type.Exactly t -> contains_tvar t
      | _ -> false
    in
    let verdict =
        if agrees then " agree"
        else if into = Free then " unchecked (no slot type)"
        else if Cpp_ir.Value_type.unstated from then " unchecked (untyped value)"
        else if (match into with Exactly t -> Cpp_ir.Types.exists (fun t -> t = Auto) t | _ -> false) then
          " unchecked (generic slot)"
        else if planned = None && variables into then " unchecked (slot at type variables)"
        (* A slot whose representation the seam settles later: {!decide}
           plans nothing for it, whatever an adapter built. *)
        else if planned = None && (match into with Exactly (Obligation Opaque_type) -> true | _ -> false) then
          " unchecked (unsettled slot)"
        else if
          (* A callable said to fill a slot no callable fills: the position
             described the aggregate the value goes into, not the value's
             own slot (typed CppIR B1 gives every position its slot). *)
          planned = None
          && Option.has_some (Cpp_ir.Value_type.arrows from)
          && match into with
             | Exactly t ->
               let t = normal al t in
               Cpp_ir.Arrows.of_type t = None && not (al.boxed_source t || al.spells_as_any t)
             | _ -> false
        then " unchecked (slot is no callable's)"
        else
          " disagree decide " ^ Option.default "none" planned ^ " in " ^ Base.Probe.library () ^ " built " ^ String.concat "/" kind ^ " from "
          ^ Binders.show_value_type from ^ " into "
          ^ match into with Exactly t -> Binders.type_shape t | _ -> "?"
    in
    if String.starts_with ~prefix:" disagree" verdict then
      Base.Probe.violation "coercion shadow" Pp.(str adapter ++ str verdict)
  end;
  after

(** The C++ type a position is being generated into: what it states
    ([expected], a generator's [?expected_ty]), and where it states nothing,
    the enclosing function's return type -- which a tail position lands in.
    The one place that precedence is written down, so that "the type this
    position expects" cannot mean the position at one site and the enclosing
    return type at another. *)
let position_cpp_ty ~(ret : Cpp_ir.Lowered.Type.t option) (expected : Cpp_ir.Lowered.Type.t option) =
  match expected with
  | Some _ as t -> t
  | None -> ret

(** A callable handed to a parameter the callee declared at one of its own
    type variables has to arrive under a name: a closure's type cannot be
    spelled, so it can never agree with the same type variable as deduced
    from another argument -- [f (nat -> nat) S []], where the list argument
    settles the variable on [std::function<uint64_t(uint64_t)>].
    [Cpp_ir.Expr.Function_value] gives the closure that very type, deduced from it.

    The parameter type must be the callee's own, before this call site's
    instantiation is substituted into it: it is the template parameter that
    C++ has to deduce, not what it should deduce to. *)
let name_fn_arg_plan param_core_ty (value : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Coercion.plan option =
  match (resolve_meta param_core_ty, value) with
  | Core.Type.Variable _, Lambda _ -> Some Name_closure
  | _ -> None

(** Apply a callee recovered from a bare [std::any], one argument at a time.

    Nothing about a boxed callable says how many arguments it takes: the
    producer's lambda stops at the first codomain that erases, so a value of an
    opaque function type ([nfun 2], a type-level [Fixpoint]) is a chain of unary
    [std::function<std::any(std::any)>]s.  Handing it every argument at once
    would cast it to a signature it was never stored at. *)
let apply_erased_curried (callee : Cpp_ir.Lowered.Expr.t) arg_exprs : Cpp_ir.Lowered.Expr.t =
  List.fold_left
    (fun (f : Cpp_ir.Lowered.Expr.t) a ->
      match f with
      (* A callable boxed right here never lost its type: recovering it would
         be a cast straight back to what it already was. *)
      | Box (_, callable) -> Cpp_ir.Build.call callable [a]
      | _ -> Erased_call (f, a) )
    callee arg_exprs

(** Apply a callee whose static C++ type is the erased [std::any] to
    arguments already boxed ({!coerce} at [Any]).  [std::any] is not
    callable, so the canonical [std::function<std::any(std::any...)>]
    adapter the producer stored via {!any_slot_plan} is recovered with an
    [any_cast].  The result is a [std::any]. *)
let apply_erased_callee callee boxed_args = apply_erased_curried callee boxed_args

(** Adapt a callable produced with fewer parameters than its use site expects.
    A body like [fun f acc => f acc] is eta-reduced before it reaches here, so
    the lambda takes one argument where the slot's type takes two; the missing
    arguments are supplied by eta-expansion, applying what the shorter lambda
    returns to the arguments it did not take
    ({!Cpp_passes.Coercions.eta_short}).

    [core_arity] is how many arguments the slot's Core type takes: a lambda
    that takes fewer than its C++ slot but as many as its Core type is curried
    on purpose, not shortened, and is left alone -- as is one whose body
    [returns_a_lambda], having spelled the remaining arguments out itself. *)
let eta_short_plan ?(expected_ty : Cpp_ir.Lowered.Type.t option) ~core_arity ~returns_a_lambda ~arity () :
    Cpp_ir.Lowered.Coercion.plan option =
  match Option.map strip_cpp_ref_const expected_ty with
  | Some (Function (domain, _)) when arity > 0 && core_arity > arity && List.length domain > arity && not returns_a_lambda ->
    Some (Eta_short {domain; arity})
  | _ -> None

(** [coerce ?term ?from ~into expr] adapts [expr] across a representation
    boundary: it is the single place that decides between boxing, [any_cast],
    [crane_erase_fn] and doing nothing.

    It first classifies the source side as boxed, opaque, concrete or unknown,
    and then reads the answer off that.  The classification rests on
    {!Cpp_ir.Types.is_box}, not on {!Cpp_ir.Types.prints_as_any}:
    an opaque type also prints as [std::any], but it is an admission that
    the representation is unknown, and nothing may be boxed or cast on the
    strength of it.  A boundary with an opaque type on either side is therefore
    left alone, for the representation-tolerant helpers in [crane_fn.h] to
    sort out at instantiation time.  The pointer dimension (bare value versus
    [shared_ptr]) is delegated to {!Cpp_passes.Convert.gen_type_conversion_expr}, which already
    handles it.

    Omit [from] where the value's C++ type is not tracked -- a freshly
    generated constructor argument, say.  The value is then taken to be
    concrete but unnamed, which licenses boxing it (boxing any value is
    well-formed) but never an [any_cast] out of it, which would be a claim
    about a representation we cannot see.

    [term] is the Core expression [expr] was generated from.  It is consulted
    only for the one question a missing [from] leaves open: whether the value
    is a function, and so has to be adapted by [crane_erase_fn] before it is
    boxed. *)
let rec ue_plan cx ~term ~(from : Cpp_ir.Lowered.Type.t option) ~(into : Cpp_ir.Lowered.Type.t) ~lambda :
    Cpp_ir.Lowered.Coercion.plan option =
  let source = Erasure.classify_erasure cx from in
  let same_type = match from with Some f -> cpp_ty_eq f into | None -> false in
  if same_type || into = Void then None
  else
    match source with
    (* Casting a box to a name that is itself the box is not a recovery but
       an [any_cast<std::any>], which only succeeds on a doubly-boxed value
       and otherwise throws. *)
    | `Boxed when Erasure.spells_as_any cx into -> None
    (* A closure built here is not a box, whatever its erased type says: what
       is boxed is what it returns -- [@id lit] eta-expanded, with [id : ID]
       erased to [std::any id(std::any)], read at [Endo<lit>].  Its returns
       are recovered at the codomain instead. *)
    | `Boxed ->
      let lambda =
        if not lambda then None
        else
          match Types.unfold_cpp_typedef cx (empty_env ()) into with
          | Function (_, cod) -> Some (cod, ue_plan cx ~term:None ~from:(Some Any) ~into:cod ~lambda:false)
          | _ -> None
      in
      Some (Recover_box {into; lambda})
    (* Nothing may be boxed or cast on the strength of an admission that the
       representation is unknown. *)
    | `Opaque -> None
    | (`Unknown | `Concrete _) as concrete_source -> (
      let is_function_value =
        match concrete_source with
        | `Concrete (Function _) -> true
        | `Concrete _ -> false
        | `Unknown -> ( match term with Some t -> Erasure.core_expr_is_function_value cx t | None -> false )
      in
      if Cpp_ir.Types.is_box into then Some (Box_value (Any, is_function_value))
      else
        match into with
        (* A slot that erased its domain -- a record field whose Rocq type is
           [dty -> nat] at a value-dependent [dty], so
           [std::function<uint64_t(std::any)>] -- does not accept a closure
           written at the concrete domain, nor a generic lambda (which has no
           signature to convert from).  It takes one through the same
           [crane_erase_fn] adapter an erased parameter uses, whether or not the
           result erased along with the arguments. *)
        | Function (_, cod) when is_function_value && erased_domain_fun_ty into -> Some (Erase_as (At_signature cod))
        (* The mirror image: a callable whose result erased -- a constant
           whose Rocq type hides its quantifier behind a type alias, or whose
           result a type index alone pins down -- reaching a slot that names
           that result concretely.  It is called through a lambda that gives
           each argument the shape the callable declares and recovers what it
           returns. *)
        | Function (dom, cod)
          when (not (Cpp_ir.Types.prints_as_any cod))
               &&
               match concrete_source with
               | `Concrete (Function (_, scod)) -> Cpp_ir.Types.prints_as_any scod
               | _ -> false ->
          let sdom, scod =
            match concrete_source with
            | `Concrete (Function (d, c)) -> (d, c)
            | _ -> ([], Any)
          in
          let args =
            List.mapi
              (fun i ty ->
                let into = Option.default Cpp_ir.Type.Any (List.nth_opt sdom i) in
                ue_plan cx ~term:None ~from:(Some ty) ~into ~lambda:false )
              dom
          in
          Some (Recover_call {domain = dom; args; result = ue_plan cx ~term:None ~from:(Some scod) ~into:cod ~lambda:false})
        | _ -> (
          match concrete_source with
          | `Concrete f when not (Cpp_ir.Types.prints_as_any into) -> Some (Represent (f, into))
          | _ -> None ) )

(** The kind of adapter [e] is, as {!coerce} builds them, named as the
    plan {!decide} would name it. *)
let coerced_kind : Cpp_ir.Lowered.Expr.t -> string = function
  | Box _ | Converting_construct (Any, _) -> "box"
  | Erase_callable _ -> "erase"
  | Unbox _ | Any_cast _ | Converting_construct (_, [(Unbox _ | Any_cast _)]) -> "unbox"
  | Lambda _ -> "recover"
  | Convert _ -> "convert"
  | Container_cast _ -> "container cast"
  | _ -> "other"

(** [crossing_plan ~from ~into]: a value whose C++ type is [from],
    read at [into] where the two differ only in how their arrows are grouped
    ({!Cpp_ir.Types.arrow_site}) -- a value spelled where it was declared reaching
    a slot a type argument spells curried, or back.  [crane_convert] regroups
    every function the value holds ([crane_cast_to] for [crane::fn] of
    another arity).  A function value itself is not this: it reaches a slot
    through the adapter {!eta_global_plan} plans,
    whose type is the slot's. *)
let crossing_plan ~(from : Cpp_ir.Lowered.Type.t) ~(into : Cpp_ir.Lowered.Type.t) : Cpp_ir.Lowered.Coercion.plan option =
  let from = strip_cpp_ref_const from and into = strip_cpp_ref_const into in
  match (from, into) with
  | Function _, _ | _, Function _ -> None
  | _ when from = into || not (Cpp_ir.Types.same_arrows from into) -> None
  | _ when Cpp_ir.Types.prints_as_any from || Cpp_ir.Types.prints_as_any into -> None
  | _ -> Some (Convert_to into)

(** The C++ type the value [e] has where that is known without generating
    it: a variable's binder type as planned, a global value's declared type.
    [None] for anything else.  [agree] says when the planned and the
    recorded binder type give the caller one answer
    ({!Binders.planned_binder_type_or_derive}). *)
let value_cpp_type cx ~agree env e =
  match strip_magic e with
  | Core.Expr.Bound_variable {index = j; occurrence = occ} ->
    Binders.planned_binder_type_or_derive cx ~use:"value's type" ~agree env j occ
  | Core.Expr.Global ({callee = r; _} as use) when Base.Core_util.Var_types.is_empty (Base.Core_util.written_type_args use) ->
    Option.map (Types.cpp_of_core cx env) (callee_core_type cx r)
  | _ -> None

(** Whether a coercion is one the Rocq indices rule out, rather than one C++
    can perform.

    Extraction records [Core.Expr.Coerce (unit, nat, _, _)] for the [vnil] branch of a match
    on [vec (S n)] whose [return] clause computes [unit] there: a branch whose
    type differs from the type the match was instantiated at is one the
    scrutinee's index makes impossible.  [unit] is where this shows up
    unambiguously -- it carries no information, so no value of it can be
    converted to anything else, and a position holding one at another type can
    only be a position that is never reached.  What it returns is immaterial,
    and the only thing writable at an impossible type is an abort.

    The mirror is {!Functions.dead_unit_returns_to_abort}, which catches the
    same branch where extraction recorded no coercion at all and a bare [tt]
    reaches a [return]; both throw {!Cpp_build.dead_branch_message}. *)
let absurd_coercion cx from (into : Cpp_ir.Lowered.Type.t) =
  Base.Type_util.core_type_is_unit from
  && (not (is_cpp_unit_type into))
  && into <> Void
  && not (Types.resolves_to_any_type cx into)

(** [return e], of type [from], from a function answering the type variable
    [into]: the index a match refined, [A] in the branch [Next : op nat] of
    [run : op A -> itree E A].  C++ instantiates the branch at every [A], and
    decides once it does whether it is the one the index allows. *)
let return_at_index ~(from : Cpp_ir.Lowered.Type.t) ~(into : Cpp_ir.Lowered.Type.t) e : Cpp_ir.Lowered.Stmt.t =
  If_constexpr
    { test = Convertible (into, Reference (Lvalue, Const from));
      then_ = [Return (Some (Convert (into, e)))];
      else_ = [Throw Cpp_build.dead_branch_message] }

(** Whether a value of type [from] returned at [into] is one a match refined
    [into] to ({!return_at_index}). *)
let refined_index ~(from : Cpp_ir.Lowered.Type.t) ~(into : Cpp_ir.Lowered.Type.t) =
  match into with
  | Variable _ ->
    from <> Void && from <> Auto
    && (not (contains_tvar from))
    && not (Cpp_ir.Types.exists (fun t -> Cpp_ir.Types.prints_as_any t || has_obligation t) from)
  | _ -> false

(** The C++ type of a global named at the Core type [core_ty], an
    instantiation of [decl], the type it is declared at where given: its
    arrows grouped as the declaration groups them
    ({!Types.spell_as_declared}), so [twice] at [A := nat -> nat] takes its
    step as [crane::fn<F(F)>] and its argument, not three arguments in one
    group. *)
let declared_cpp cx env ?(decl : Core.Type.t option) core_ty =
  Option.map
    (fun t ->
      let c = Types.cpp_of_core cx env t in
      match decl with Some d -> Types.spell_as_declared d c | None -> c )
    core_ty

(** Make a global named in value position into an expression a caller can
    invoke ({!Cpp_passes.Coercions.eta_global}), given the Core type
    [core_ty] it is used at, the slot type [expected_ty], the arrow site
    [callee_site] it is spelled at, and whether an erased callable parameter
    keeps its signature ([exact]).  [None] where its name is a value
    already. *)
let eta_global_plan cx env ?(expected_ty : Cpp_ir.Lowered.Type.t option) ?decl ~callee_site ~exact core_ty : Cpp_ir.Lowered.Coercion.plan option =
  let declared = declared_cpp cx env ?decl core_ty in
  match Cpp_passes.Coercions.eta_global_outer ~declared ~into:expected_ty with
  | None -> None
  | Some _ -> Some (Eta_global {declared; into = expected_ty; site = callee_site; exact})

(** The mirror of {!recover_carrier_result}: a value reaching a parameter the
    callee declared as a carrier applied to a type variable -- [M A], a
    {!Core.Type.Variable_app} -- arrives at whatever element the caller had, while a
    dictionary stores its methods at the erased one.

    Letting C++ convert implicitly is not enough.  A Crane carrier has a
    generated converting constructor and crosses on its own, but a custom one
    need not: [std::optional<std::any>] accepts {e anything}, so the whole
    [std::optional<Nat>] goes into the box and the consumer's [any_cast<Nat>]
    throws.  Asking the helper is the same question the result side asks, and
    it is the identity where the two instantiations already agree.

    Only for a value.  A function reaching such a slot is the erasure question
    above, already answered there; a carrier's element walk applied to a
    closure is not a conversion but a compile error.

    And only where the element is erased, which is the whole of the mismatch:
    a carrier written at a concrete element is already the caller's own type,
    and naming it again buys nothing while asking the head to be spelled as a
    template -- which a declaration that kept it a phantom [typename] will not
    accept. *)
let convert_carrier_plan cx param_core_ty (param_cpp_ty : Cpp_ir.Lowered.Type.t) e : Cpp_ir.Lowered.Coercion.plan option =
  let elem_is_erased =
    match param_cpp_ty with
    | Apply (_, args) -> List.exists Cpp_ir.Types.prints_as_any args
    | _ -> false
  in
  match resolve_meta param_core_ty with
  | Core.Type.Variable_app _
    when (not (Cpp_ir.Types.prints_as_any param_cpp_ty))
         && elem_is_erased
         && (not (Erasure.core_expr_is_function_value cx e))
         && (match param_cpp_ty with Function _ -> false | _ -> true) ->
    Some (Convert_to param_cpp_ty)
  | _ -> None

(** [erased_param env param_ty]: the parameter's C++ type, and the shape a
    function-valued argument is wrapped at when it is the canonical erased
    [std::function<std::any(std::any...)>] adapter (e.g. a class method
    polymorphic in its own type argument, [forall A, (A -> A) -> A -> A]):
    a concrete closure does not convert to the erased signature. *)
let erased_param cx env param_core_ty =
  let open Cpp_ir.Expr.Erase_shape in
  (* The callee has already written this parameter down, so any opaque type in
     it has been spelled [std::any] in the header and the slot really is
     boxed. *)
  let param_cpp_ty = materialise_opaque (Types.cpp_of_core cx env param_core_ty) in
  let erased_fn_param =
    match param_cpp_ty with
    (* An erased domain takes the adapter, at whatever result the signature
       kept: a parameter that erases only its ARGUMENTS (e.g.
       [std::function<typename I::M(std::any)>] for a higher-kinded class
       method) keeps that result type, since erasing it too would box the
       result twice. *)
    | Function (dom, cod)
      when List.exists (fun t -> Cpp_ir.Types.prints_as_any t || names_erased_alias t) dom ->
      Some (At_signature (if Cpp_ir.Types.prints_as_any cod then Any else cod))
    | Function (_, Any) -> Some (At_signature Any)
    (* The whole parameter is boxed -- a type-level [Fixpoint] landing on
       [using sem = std::any], say.  A callee that applies such a value goes
       through the canonical [std::function<std::any(std::any)>] adapter,
       so a raw closure dropped into the [std::any] would not match the cast
       that reads it back out. *)
    | ty when Types.resolves_to_any_type cx ty -> Some Boxed_whole
    | _ -> None
  in
  (* The instantiation this call sees may still hide an erasure the callee's
     declaration made: a functor's [S.sem a] -- a type family applied to a
     value -- is erased in [Make]'s body, and [Make<Inst>]'s call site reads it
     as [Inst::sem].  The parameter is declared at the erased domain. *)
  let erased_fn_param =
    match erased_fn_param with
    | Some _ -> erased_fn_param
    | None -> (
      let rec mentions_family t =
        match resolve_meta t with
        | Core.Type.Global_app {head = r; type_arguments = args; _} ->
          Erasure.value_indexed_family r || List.exists mentions_family args
        | Core.Type.Arrow {parameter = a; result = b} -> mentions_family a || mentions_family b
        | Core.Type.Variable_app {arguments = args; _} -> List.exists mentions_family args
        | _ -> false
      in
      match expand_core_fun_alias param_core_ty with
      | Core.Type.Arrow _ as t
        when List.exists mentions_family (core_domains t) ->
        let cod = core_codomain t in
        if mentions_family cod then Some (At_signature Any)
        else Some (At_signature (Types.cpp_of_core cx env cod))
      | _ -> None )
  in
  (param_cpp_ty, erased_fn_param)

(** The argument [e] adapted to the parameter the callee declared at
    [param_ty] ({!erased_param}): a callable through [crane_erase_fn] where
    the parameter is erased, a carrier converted ({!convert_carrier_plan}). *)
let erase_fn_arg_plan cx env param_core_ty e : Cpp_ir.Lowered.Coercion.plan option =
  let param_cpp_ty, erased_fn_param = erased_param cx env param_core_ty in
  match erased_fn_param with
  | Some shape when Erasure.core_expr_is_function_value cx e -> Some (Erase_as shape)
  | _ -> convert_carrier_plan cx param_core_ty param_cpp_ty e

(** [carrier_result_plan ~fun_ty ~n_args ~want]: a call whose declared
    result is a carrier applied to a type variable -- [M A], a
    {!Core.Type.Variable_app} -- converted into the same carrier at the
    element the position means.

    A dictionary stores its methods monomorphically, so such a result comes
    back at the erased element whatever the call's own arguments were, and only
    an elementwise conversion gets from [M<std::any>] to [M<Nat>].  [fun_ty] is
    the callee's Core function type, or [None] where the caller knows the
    question does not arise. *)
let carrier_result_plan ~fun_ty ~n_args ~(want : Cpp_ir.Lowered.Type.t option) : Cpp_ir.Lowered.Coercion.plan option =
  let carrier_result =
    match Option.map (core_codomain_after n_args) fun_ty with
    | Some (Some (Core.Type.Variable_app _)) -> true
    | _ -> false
  in
  match want with
  (* A reified monadic carrier is a [shared_ptr], not a container: it has no
     elements to walk, and getting from one element type to another is the
     reification path's business, not a cast's. *)
  | Some (Shared_pointer _) -> None
  | Some want when carrier_result && not (Cpp_ir.Types.prints_as_any want) -> Some (Recast_carrier want)
  | _ -> None

(** A list computed at a concrete element type (a call's result, a variable)
    going into a [Family_box] slot ([den t]): the family's generic consumers
    read it with every level boxed in turn -- its elements, and their
    components and elements -- so it is boxed at that shape
    ([crane_deep_box]), whatever container the [list] mapping makes it.  A
    literal needs no conversion, being built at the erased shape already (its
    slot is [Boxed]). *)
let deep_box_plan cx e : Cpp_ir.Lowered.Coercion.plan option =
  match strip_magic e with
  | Core.Expr.Construct _ -> None
  | e -> (
    match
      Option.bind (infer_core_body_type e) (fun t ->
          Cpp_passes.Erasure.erased_list_shape (Types.cpp_of_core cx (empty_env ()) t) )
    with
    | Some _ -> Some Box_list_deep
    | None -> None )

(** A value [e], built as [value], stored into a boxed slot of kind [kind],
    adapted to the shape its consumers read back out of the box.  A function
    value is read with [any_cast<std::function<std::any(std::any)>>], which
    is what the [crane_erase_fn] runtime helper builds, deducing the
    callable's signature with [std::function] CTAD; a list in a
    [Family_box], by {!deep_box_plan}.  A [Var_box] -- an existential's
    payload -- is read at whatever type its consumer knows, and keeps any
    other value as it is, as does a callable already adapted. *)
let any_slot_plan cx kind e (value : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Coercion.plan option =
  match value with
  | Erase_callable _ -> None
  | _ when Erasure.core_expr_is_function_value cx e -> Some (Erase_as Boxed_whole)
  | _ -> ( match kind with Family_box -> deep_box_plan cx e | Var_box -> None )

(** The adapters that go through {!into_slot}, each by the name its
    parameters are prefixed with (its origin tag), carrying what its
    expansion reads beyond the value and the slot. *)
type origin =
  | Rg  (** [_rg], a curried value at a flat slot *)
  | Ee of {core_arity : int; returns_a_lambda : bool; arity : int}  (** {!eta_short_plan}: [_ee] *)
  | Ec of {
      cx : Lowering_state.t;
      env : env;
      core_ty : Core.Type.t option;
      decl : Core.Type.t option;
      callee_site : Cpp_ir.Types.arrow_site;
      exact : bool;
    }  (** {!eta_global_plan}: [_ec], a value from {!named_value} *)
  | Crossing  (** {!crossing_plan}: [crane_convert] *)
  | Tvar_name of Core.Type.t  (** {!name_fn_arg_plan}: [crane::fn] *)
  | Ue of {
      cx : Lowering_state.t;
      term : Core.Expr.t option;
      from : Cpp_ir.Lowered.Type.t option;
    }  (** {!coerce}: box, unbox, erase, recover ([_ue]), convert *)
  | Param of {
      cx : Lowering_state.t;
      env : env;
      param_core_ty : Core.Type.t;
      term : Core.Expr.t;
    }  (** {!erase_fn_arg_plan} at {!param_slot}: erase a callable, convert a carrier *)
  | Mapping_name
      (** {!Cpp_passes.Coercions.name_at}: a callable at an inline mapping's parameter
          declared at a type variable, named *)
  | Any_slot of {
      cx : Lowering_state.t;
      kind : box_kind;
      term : Core.Expr.t;
    }  (** {!any_slot_plan}: a value stored in a box *)
  | Family_list of {
      cx : Lowering_state.t;
      term : Core.Expr.t;
    }  (** {!deep_box_plan}: a list stored in a [Family_box] *)
  | Carrier_result of {
      fun_ty : Core.Type.t option;
      n_args : int;
    }  (** {!carrier_result_plan}: a carrier returned at the erased element *)
  | Built of Cpp_ir.Lowered.Coercion.plan
      (** a plan its site decides ({!built}): a cast of what the site knows
          is boxed, a callable it erases *)
  | Pa
      (** {!Cpp_passes.Coercions.nest}: the closure a partial application leaves
          ({!Cpp_ir.Typed.apply}), regrouped by nesting its own
          parameters rather than wrapped *)

(** The adapter an origin names, for the shadow check. *)
let origin_name = function
  | Rg -> "regroup_value"
  | Ee _ -> "eta_expand_to_expected"
  | Ec _ -> "curry_value_to_expected"
  | Crossing -> "regroup_crossing"
  | Tvar_name _ -> "name_fn_arg_for_tvar_param"
  | Ue _ -> "coerce"
  | Param _ -> "erase_fn_arg_for_param"
  | Pa -> "grouped_lambda"
  | Mapping_name -> "mapping_name"
  | Any_slot _ -> "box_for_any_slot"
  | Family_list _ -> "deep_box_list"
  | Carrier_result _ -> "recover_carrier_result"
  | Built _ -> "site"

(** The plans an origin's expansion builds, by {!Cpp_ir.Coercion.decision_name}. *)
let builds = function
  | Rg | Ee _ | Pa -> ["regroup"]
  | Ec _ -> ["eta"; "regroup"]
  | Crossing -> ["convert"]
  | Tvar_name _ | Mapping_name -> ["name"]
  | Ue _ -> ["box"; "deep box"; "unbox"; "erase"; "recover"; "convert"; "container cast"]
  | Param _ -> ["erase"; "box"; "convert"]
  (* {!decide} sees a family's slot as a plain box: a deep box is a box at
     every level. *)
  | Any_slot _ | Family_list _ -> ["box"; "deep box"]
  | Carrier_result _ -> ["container cast"]
  | Built (Cast_box _) -> ["unbox"]
  | Built (Erase_as Boxed_whole) -> ["box"]
  | Built (Erase_as (At_signature _)) -> ["erase"]
  (* A crossing the Core coercion says is one type ({!crossing_index_plan}),
     which {!decide}, reading the two types alone, cannot tell from two. *)
  | Built (Convert_to _) -> ["convert"; "none"]
  | Built _ -> []

(** Whether {!decide} answers for a value of type [from] at [into]: a typed
    value and a slot that states a type, neither mentioning a type variable
    (the two may number them differently), the slot no generic one, and not
    a callable said to fill a slot no callable fills (a position describing
    the aggregate the value goes into).  Where it does not, the adapter's
    own test decides, from the term. *)
let decides al (from : Cpp_ir.Lowered.Value_type.t) (into : Cpp_ir.Lowered.Slot_type.t) =
  match into with
  | Exactly t ->
    (not (Cpp_ir.Value_type.unstated from))
    && (not (contains_tvar t))
    && (not (Cpp_ir.Types.exists (fun t -> t = Auto) t))
    && (match from with
        | Typed f -> not (contains_tvar f)
        | Closure a | Function_name (_, a) -> not (contains_tvar (Cpp_ir.Arrows.to_type a))
        | _ -> true)
    &&
    let t = normal al t in
    not
      (Option.has_some (Cpp_ir.Value_type.arrows from)
       && Cpp_ir.Arrows.of_type t = None
       && not (al.boxed_source t || al.spells_as_any t))
  | _ -> false

(** The plan the adapter [origin] names makes for a value [x] whose form
    is [value] ({!Cpp_passes.Coercions.head}) at the slot [into]: what its
    expansion reads, decided here from the context. *)
let plan_of origin (x : Cpp_ir.Typed.t) ~(value : Cpp_ir.Lowered.Expr.t) (into : Cpp_ir.Lowered.Slot_type.t) :
    Cpp_ir.Lowered.Coercion.plan option =
  let stated = match into with Exactly t -> Some t | _ -> None in
  match (origin, x.ty, stated) with
  | Rg, Typed from, Some into -> Some (Regroup_curried (from, into))
  | Crossing, Typed from, Some into -> crossing_plan ~from ~into
  | Ee {core_arity; returns_a_lambda; arity}, _, expected_ty ->
    eta_short_plan ?expected_ty ~core_arity ~returns_a_lambda ~arity ()
  | Ec {cx; env; core_ty; decl; callee_site; exact}, _, expected_ty ->
    eta_global_plan cx env ?expected_ty ?decl ~callee_site ~exact core_ty
  | Tvar_name t, _, _ -> name_fn_arg_plan t value
  | Ue {cx; term; from}, _, Some into ->
    ue_plan cx ~term ~from ~into ~lambda:(match value with Lambda _ -> true | _ -> false)
  | Ue _, _, None -> None
  | Param {cx; env; param_core_ty; term}, _, _ -> erase_fn_arg_plan cx env param_core_ty term
  | Mapping_name, _, _ -> ( match into with Template_parameter spelled -> Some (Name_at spelled) | _ -> None )
  | Pa, _, into -> Some (Nest into)
  | Any_slot {cx; kind; term}, _, _ -> any_slot_plan cx kind term value
  | Family_list {cx; term}, _, _ -> deep_box_plan cx term
  | Carrier_result {fun_ty; n_args}, _, want -> carrier_result_plan ~fun_ty ~n_args ~want
  | Built p, _, _ -> Some p
  | (Rg | Crossing), _, _ -> None

(** [into_slot ~origin x into]: [x] put in the slot [into] through the
    adapter [origin] names.  Where {!decide} answers ({!decides}), its plan
    decides whether the adapter is built at all; elsewhere the adapter's own
    test does.  Held to {!decide} under [CRANE_CHECK_IR] ({!shadow}). *)
let into_slot ~origin (x : Cpp_ir.Typed.t) (into : Cpp_ir.Lowered.Slot_type.t) =
  let al =
    match origin with
    | Ec {cx; _} | Ue {cx; _} | Param {cx; _} | Any_slot {cx; _} | Family_list {cx; _} -> aliases_in cx
    | _ -> as_written
  in
  (* The adapters that decide from the Core term (a box for an erased slot,
     a deep box, a carrier result) and a site's own cast keep their own
     test: {!decide} does not gate them, {!shadow} holds them to it. *)
  let own_test = match origin with Any_slot _ | Family_list _ | Carrier_result _ | Built _ -> true | _ -> false in
  (* [std::any] built from what is a [std::any] already, once aliases are
     followed, is the box itself (C++'s converting constructor excludes the
     box's own type): an identity {!coerce} still spells, kept because
     output relies on it. *)
  let box_of_box =
    match (origin, x.ty) with
    | Ue _, Typed t -> al.spells_as_any (normal al t) || Cpp_ir.Types.prints_as_any (normal al t)
    | _ -> false
  in
  let value = Cpp_passes.Coercions.head x.expr in
  let plan =
    if (not own_test) && decides al x.ty into && not box_of_box then
      match decide_with al x.ty into with
      | Some p when List.mem (Cpp_ir.Coercion.decision_name p) (builds origin) -> plan_of origin x ~value into
      | _ -> None
    else plan_of origin x ~value into
  in
  let built = match plan with Some p -> Cpp_passes.Coercions.expand p value | None -> value in
  (* What was built, named as the plan {!decide} would name it. *)
  let kind =
    match origin with
    | Ue _ -> ( match coerced_kind built with "box" when box_of_box -> ["box"; "none"] | k -> [k] )
    | Param _ -> (
      match built with
      | Erase_callable (Boxed_whole, _) -> ["box"]
      | Erase_callable _ -> ["erase"]
      | Convert _ -> ["convert"]
      | _ -> ["other"] )
    (* A value already of a nameable type, or one only C++ knows the type
       of, is named all the same: the text keeps it in an [auto], and the
       copy is an identity C++ performs, kept because output relies on it. *)
    | Mapping_name -> ( match x.ty with Typed _ | Deduced _ -> ["name"; "none"] | _ -> builds origin )
    | _ -> builds origin
  in
  let built = shadow ~al ~adapter:(origin_name origin) ~kind x.ty into ~before:value built in
  (* The node stands for what was built; its expansion is the finishing
     pass {!Cpp_passes.Coercions.decl}'s. *)
  match plan with
  | Some plan when built != value -> (Coerce ({from = x.ty; into; plan}, x.expr) : Cpp_ir.Lowered.Expr.t)
  | _ -> x.expr

(** [moving x e]: the adapter the coercion [e] builds holding the variable
    [x] it reads by move. *)
let moving x (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
  match e with Coerce (c, v) -> Coerce ({c with plan = Moving (x, c.plan)}, v) | e -> e

let slot_of_expected (t : Cpp_ir.Lowered.Type.t option) : Cpp_ir.Lowered.Slot_type.t =
  match t with Some t -> Exactly t | None -> Free

(** The value a global or variable named at the Core type [core_ty] is,
    typed for {!into_slot} at origin [Ec]: a global's name at the grouping
    it is declared at, a variable at its type. *)
let named_value cx env ?decl core_ty (cglob : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Typed.t =
  let declared = declared_cpp cx env ?decl core_ty in
  let from : Cpp_ir.Lowered.Value_type.t =
    match (Cpp_ir.Typed.head cglob, declared) with
    | Entity (r, _, _), Some (Function (dom, cod)) -> (
      match name_arrows dom cod with
      | Some a -> Function_name (r, a)
      | None -> Typed (Function (dom, cod)) )
    | _, Some t -> Typed t
    | _, None -> Deduced Untranslated
  in
  Cpp_ir.Typed.v ~ty:from cglob

(** {!ue_plan} through {!into_slot}.  The value's type is [from] where the
    caller states the box it comes from, else [value]'s where [value] is the
    lowered [expr] itself, else the type [expr] carries. *)
let coerce cx ?term ?(from : Cpp_ir.Lowered.Type.t option) ?(value : Cpp_ir.Typed.t option)
    ~(into : Cpp_ir.Lowered.Type.t) (expr : Cpp_ir.Lowered.Expr.t) =
  (* A lambda is a closure, whatever box the caller says it comes from. *)
  let from_ty : Cpp_ir.Lowered.Value_type.t =
    match (from, value, Cpp_ir.Typed.head expr) with
    | _, _, Lambda _ -> Option.default Cpp_ir.Typed.unannotated (Cpp_ir.Typed.carried expr)
    | Some t, _, _ -> Typed t
    | None, Some v, _ when v.expr == expr -> v.ty
    | None, _, _ -> Option.default Cpp_ir.Typed.unannotated (Cpp_ir.Typed.carried expr)
  in
  into_slot ~origin:(Ue {cx; term; from}) (Cpp_ir.Typed.v ~ty:from_ty expr) (Exactly into)

(** [recover_boxed_component into e] opens the box when [e] is evidently a
    component read out of a pair that was recovered from one.  The context's
    type [into] is what the value is declared to be; the emitted expression is
    the evidence that it is physically a [std::any]. *)
let recover_boxed_component cx into (e : Cpp_ir.Lowered.Expr.t) =
  if Erasure.yields_boxed_component e then coerce cx ~from:Any ~into e else e

(** [recover_boxed_result ~boxed ~expected expr] casts the result of a call
    back into the type the position expects -- see {!position_cpp_ty} -- when
    [boxed]
    says the callee hands back a [std::any] whatever its Core type claims,
    because its codomain erases or because it was itself recovered from a box
    and so goes through the canonical [std::function<std::any(std::any...)>]
    adapter.

    [boxed] is a statement about the callee, not a guess, so the recovery is
    unconditional: unlike {!unbox_into} it casts at a template parameter too,
    which inside a template is the one name the result has. *)
let recover_boxed_result cx ~ret ~boxed ~expected expr =
  match position_cpp_ty ~ret expected with
  | Some into when boxed -> coerce cx ~from:Any ~into expr
  | _ -> expr

(** [unbox_into into e] recovers [e] from its box at [into], where the
    position stated a type to recover it at, and leaves it boxed otherwise. *)
let unbox_into cx into e =
  match into with
  | Some into when states_unboxed_target into -> coerce cx ~from:Any ~into e
  | _ -> e

(** [open_box cx ~into x] -- [x] opened at [into], where it is evidently a
    box ({!Erasure.hands_back_a_box}: a call through the erased convention,
    or of a method declared to return one) and [into] states a type to
    recover it at ({!states_unboxed_target}); [None] where it is left as
    lowered.  The one guard of every site opening a box Core records no
    crossing for: a scrutinee, a projected record, an argument. *)
let open_box cx ~into (x : Cpp_ir.Typed.t) =
  if Erasure.hands_back_a_box cx x && states_unboxed_target into then Some (coerce cx ~from:Any ~into x.expr)
  else None

(** The slot of a parameter the callee declares at [param_core_ty], for
    {!erase_fn_arg_plan}. *)
let param_slot cx env param_core_ty : Cpp_ir.Lowered.Slot_type.t =
  (* The parameter as the callee declares it: erased where only the Core
     type says so, a value-indexed family the C++ type in this scope does
     not show ([fn(Inst::sem)->bool], [sem] erased in the functor's
     body). *)
  match erased_param cx env param_core_ty with
  | Function (dom, _), Some (At_signature cod) -> Exactly (Function (List.map (fun _ -> Cpp_ir.Type.Any) dom, cod))
  | _, Some Boxed_whole -> Exactly Any
  | t, _ -> Exactly t
  | exception e when CErrors.noncritical e -> Free

(** The argument [e], lowered as [expr], at the parameter the callee
    declares at [param_core_ty]: of [value]'s type where [value] is [expr]
    itself, else of the type [expr] carries. *)
let at_param cx env ?(value : Cpp_ir.Typed.t option) param_core_ty e (expr : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
  let x =
    match value with
    | Some v when v.expr == expr -> v
    | _ -> Cpp_ir.Typed.of_node ~fallback:Cpp_ir.Typed.unannotated expr
  in
  into_slot ~origin:(Param {cx; env; param_core_ty; term = e}) x (param_slot cx env param_core_ty)

(** A global or variable named at the Core type [core_ty] put in the slot
    [expected_ty] states ({!eta_global_plan}). *)
let eta_global cx env ?expected_ty ?decl ?(callee_site = Cpp_ir.Types.Declared) ?(exact = false) core_ty cglob =
  into_slot ~origin:(Ec {cx; env; core_ty; decl; callee_site; exact}) (named_value cx env ?decl core_ty cglob)
    (slot_of_expected expected_ty)

(** [built plan x into]: [x] adapted to [into] as its site decides
    ([plan]), through {!into_slot}: the site's own test stands, and the
    shadow check holds the plan to {!decide}. *)
let built plan (x : Cpp_ir.Typed.t) into = into_slot ~origin:(Built plan) x into

(** [unbox ?tolerant into e]: [e], which its site knows is a box, read at
    [into] ({!Cpp_passes.Erasure.unbox}, or [unbox_tolerant] where
    [tolerant]). *)
let unbox ?(tolerant = false) (into : Cpp_ir.Lowered.Type.t) (e : Cpp_ir.Lowered.Expr.t) =
  (* An [any_cast] to a type written as a box does not open it. *)
  if (not tolerant) && Cpp_ir.Types.prints_as_any into then e
  else built (Cast_box {into; tolerant}) (Cpp_ir.Typed.typed Any e) (Exactly into)

(** [erase shape e]: the callable [e] erased as [shape] ({!Cpp_ir.Expr.Erase_callable}),
    its site's decision. *)
let erase shape (e : Cpp_ir.Lowered.Expr.t) =
  built (Erase_as shape) (Cpp_ir.Typed.of_node ~fallback:Cpp_ir.Typed.unannotated e) Free
