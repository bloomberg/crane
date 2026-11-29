(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Rewriting and searching types, at either phase.  A [decltype]'s
    expression is never entered: it is an expression, and a rewrite of the
    code around it reaches it there. *)

open Grammar

(** Whether [t] is written as the erased box [crane::obj]: the erased types,
    and a lowered type whose representation is not yet known. *)
let prints_as_any : type p. p Type.t -> bool = function
  | Any | Erased _ | Obligation Opaque_type -> true
  | _ -> false

(** Whether a value of type [t] is known to live inside the box, and so may
    be boxed into and cast out of.  Narrower than {!prints_as_any}: an opaque
    type ({!Representation_obligation.Opaque_type}) prints as the box but
    claims nothing about the representation.  Structural: an alias for the
    box is [Core_to_cpp.Erasure.is_boxed_source]'s to follow. *)
let is_box : type p. p Type.t -> bool = function
  | Any | Erased _ -> true
  | _ -> false

(** [rewrite f t]: where [f] answers, its answer replaces the node and is
    not descended into; elsewhere the node is rebuilt from its rewritten
    children exactly as it was -- no application is renormalised, and a type
    constructor's head is reached like any other child. *)
let rec rewrite : type p. (p Type.t -> p Type.t option) -> p Type.t -> p Type.t =
 fun f t ->
  match f t with
  | Some t -> t
  | None -> (
    let go = rewrite f in
    match t with
    | Entity_application (r, tys, args) -> Entity_application (r, List.map go tys, args)
    | Foreign fr -> Foreign {fr with types = List.map go fr.types}
    | Named (id, tys) -> Named (id, List.map go tys)
    | External (id, tys) -> External (id, List.map go tys)
    | Function (dom, cod) -> Function (List.map go dom, go cod)
    | Const t -> Const (go t)
    | Shared_pointer t -> Shared_pointer (go t)
    | Reference (k, t) -> Reference (k, go t)
    | Pointer t -> Pointer (go t)
    | Variant (k, ts) -> Variant (k, List.map go ts)
    | In_namespace (r, t) -> In_namespace (r, go t)
    | Member (t, id) -> Member (go t, id)
    | Apply (h, ts) -> Apply (go h, List.map go ts)
    | Decay t -> Decay (go t)
    | Non_deduced t -> Non_deduced (go t)
    | Rebind (h, x) -> Rebind (go h, go x)
    | Type_constructor t -> Type_constructor (go t)
    | Polymorphic_callable ts -> Polymorphic_callable (List.map go ts)
    | Type_of _ | Decltype_auto | Variable _ | Instance _ | Promoted_member _ | Void | Any | Auto | Carrier_parameter
    | Erased _ | Obligation _ ->
      t )

(** [rebind_applied_head h args] is [h], an instantiated carrier standing
    for a family written applied, read at [args]: each erased leaf inside it
    is the one argument, unless that argument is erased itself or there is
    not exactly one.  A family's own struct keeps its erased index. *)
let rebind_applied_head : type p. p Type.t -> p Type.t list -> p Type.t =
 fun h args ->
  match args with
  | [a] when not (prints_as_any a) -> (
    let family = Tparam_kinds.has_family in
    let rec sub (t : p Type.t) : p Type.t =
      match t with
      | Any | Obligation Opaque_type -> a
      | Entity_application (r, _, _) when family r -> t
      | Entity_application (r, tys, es) -> Entity_application (r, List.map sub tys, es)
      | Named (id, tys) -> Named (id, List.map sub tys)
      | External (id, tys) -> External (id, List.map sub tys)
      | Non_deduced t -> Non_deduced (sub t)
      | Rebind (h, x) -> Rebind (sub h, sub x)
      | Reference (Forwarding, t) -> Reference (Forwarding, sub t)
      | In_namespace (r, t) -> In_namespace (r, sub t)
      | Const t -> Const (sub t)
      | Function (d, c) -> Function (List.map sub d, sub c)
      | Shared_pointer t -> Shared_pointer (sub t)
      | t -> t
    in
    match h with
    | (Entity_application (r, _, _) | In_namespace (_, Entity_application (r, _, _))) when family r -> h
    | Entity_application (r, tys, es) -> Entity_application (r, List.map sub tys, es)
    | In_namespace (r, Entity_application (g, tys, es)) ->
      In_namespace (r, Entity_application (g, List.map sub tys, es))
    | h -> h )
  | _ -> h

(** [map f t] applies [f] to every type in [t], outermost first, not
    entering a type constructor: an application whose head becomes erased is
    erased, and one whose head becomes an instantiated template is that
    template read at the argument ({!rebind_applied_head}). *)
let rec map : type p. (p Type.t -> p Type.t) -> p Type.t -> p Type.t =
 fun f t ->
  let go = map f in
  let t = f t in
  match t with
  | Entity_application (r, tys, args) -> Entity_application (r, List.map go tys, args)
  | Foreign fr -> Foreign {fr with types = List.map go fr.types}
  | Named (id, tys) -> Named (id, List.map go tys)
  | External (id, tys) -> External (id, List.map go tys)
  | Function (dom, cod) -> Function (List.map go dom, go cod)
  | Const t -> Const (go t)
  | Shared_pointer t -> Shared_pointer (go t)
  | Reference (k, t) -> Reference (k, go t)
  | Pointer t -> Pointer (go t)
  | Variant (k, ts) -> Variant (k, List.map go ts)
  | In_namespace (r, t) -> In_namespace (r, go t)
  | Member (t, id) -> Member (go t, id)
  | Apply (h, ts) -> (
    let rec applied_head (h : p Type.t) =
      match h with Entity_application (_, _ :: _, _) -> true | In_namespace (_, h) -> applied_head h | _ -> false
    in
    match go h with
    | h when match h with Type_constructor h' -> prints_as_any h' | h' -> prints_as_any h' -> Any
    | h when applied_head h -> rebind_applied_head h (List.map go ts)
    | h -> Apply (h, List.map go ts) )
  | Decay t -> Decay (go t)
  | Non_deduced t -> Non_deduced (go t)
  | Rebind (h, x) -> Rebind (go h, go x)
  | Polymorphic_callable ts -> Polymorphic_callable (List.map go ts)
  | Type_of _ | Decltype_auto | Type_constructor _ | Variable _ | Instance _ | Promoted_member _ | Void | Any | Auto
  | Carrier_parameter | Erased _ | Obligation _ ->
    t

(** [apply h args] is [h] applied to [args] where a substitution puts [h] in
    head position: an erased head erases the application, an instantiated
    template is read at the argument ({!rebind_applied_head}), and a type
    constructor whose body names its {!Type.Carrier_parameter} is that body
    with the argument in its place. *)
let apply : type p. p Type.t -> p Type.t list -> p Type.t =
 fun h args ->
  let rec applied_head (h : p Type.t) =
    match h with Entity_application (_, _ :: _, _) -> true | In_namespace (_, h) -> applied_head h | _ -> false
  in
  let erased_head = match h with Type_constructor h' -> prints_as_any h' | h' -> prints_as_any h' in
  match (h, args) with
  | _ when erased_head -> Any
  | h, _ when applied_head h -> rebind_applied_head h args
  | Type_constructor body, [arg] ->
    let fired = ref false in
    let reduced =
      map
        (fun (t : p Type.t) ->
          match t with
          | Carrier_parameter ->
            fired := true;
            arg
          | t -> t )
        body
    in
    if !fired then reduced else Apply (h, args)
  | _ -> Apply (h, args)

(** [substitute sub t] replaces each numbered type variable [i] of [t] for
    which [sub] answers, reaching inside a type constructor -- replacing one
    template name with another leaves it printable -- and not inside a
    [decltype].  An application whose head was substituted is rebuilt by
    {!apply}: that is where a higher-kinded parameter's carrier arrives. *)
let rec substitute : type p. (int -> p Type.t option) -> p Type.t -> p Type.t =
 fun sub t ->
  let go = substitute sub in
  match t with
  | Variable (Index (i, _)) -> ( match sub i with Some t' -> t' | None -> t )
  | Entity_application (r, tys, args) -> Entity_application (r, List.map go tys, args)
  | Foreign fr -> Foreign {fr with types = List.map go fr.types}
  | Named (id, tys) -> Named (id, List.map go tys)
  | External (id, tys) -> External (id, List.map go tys)
  | Function (dom, cod) -> Function (List.map go dom, go cod)
  | Const t -> Const (go t)
  | Shared_pointer t -> Shared_pointer (go t)
  | Reference (k, t) -> Reference (k, go t)
  | Pointer t -> Pointer (go t)
  | Variant (k, ts) -> Variant (k, List.map go ts)
  | In_namespace (r, t) -> In_namespace (r, go t)
  | Member (t, id) -> Member (go t, id)
  | Apply (h, ts) -> apply (go h) (List.map go ts)
  | Decay t -> Decay (go t)
  | Non_deduced t -> Non_deduced (go t)
  | Rebind (h, x) -> Rebind (go h, go x)
  | Type_constructor t -> Type_constructor (go t)
  | Polymorphic_callable ts -> Polymorphic_callable (List.map go ts)
  | Type_of _ | Decltype_auto | Variable (Named _) | Instance _ | Promoted_member _ | Void | Any | Auto
  | Carrier_parameter | Erased _ | Obligation _ ->
    t

(** {!Grammar.Arrow_site}. *)
type arrow_site = Grammar.Arrow_site.t = Declared | Through_tvar | Declared_at of int

(** [spell_arrows site t] respells every function type in [t] as [site]
    spells it. *)
let spell_arrows : type p. arrow_site -> p Type.t -> p Type.t =
 fun site t ->
  match site with
  | Declared | Declared_at 0 -> t
  | Through_tvar ->
    map
      (fun (t : p Type.t) ->
        match t with
        | Function (a :: (_ :: _ as rest), cod) -> Function ([a], Function (rest, cod))
        | t -> t )
      t
  | Declared_at n -> (
    match t with
    | Function (dom, cod) when List.length dom > n ->
      let outer = List.filteri (fun i _ -> i < n) dom in
      let inner = List.filteri (fun i _ -> i >= n) dom in
      Function (outer, Function (inner, cod))
    | _ -> t )

(** Whether [p] holds of [t] or of a type inside it.  Unlike {!map}, this
    looks inside a [Type_constructor]: only its head is printed, but the head
    is printed, so it mentions whatever names it. *)
let rec exists : type p. (p Type.t -> bool) -> p Type.t -> bool =
 fun p t ->
  p t
  ||
  match t with
  | Entity_application (_, tys, _) | Named (_, tys) | External (_, tys) | Variant (_, tys) -> List.exists (exists p) tys
  | Foreign fr -> List.exists (exists p) fr.types
  | Function (dom, cod) -> List.exists (exists p) dom || exists p cod
  | Const t | Shared_pointer t | Reference (_, t) | Pointer t | In_namespace (_, t) | Member (t, _) | Decay t
  | Non_deduced t | Type_constructor t ->
    exists p t
  | Type_of _ | Decltype_auto -> false
  | Rebind (h, x) -> exists p h || exists p x
  | Apply (t, ts) -> exists p t || List.exists (exists p) ts
  | Polymorphic_callable ts -> List.exists (exists p) ts
  | Variable _ | Instance _ | Promoted_member _ | Void | Any | Auto | Carrier_parameter | Erased _ | Obligation _ ->
    false

(** Whether [a] and [b] are one type once every arrow chain in each is spelled
    curried, as a type variable spells it. *)
let same_arrows a b = spell_arrows Through_tvar a = spell_arrows Through_tvar b

(** [t] with no namespace qualifier anywhere in it. *)
let unqualified : type p. p Type.t -> p Type.t =
 fun t -> map (fun (t : p Type.t) -> match t with In_namespace (_, t) -> t | t -> t) t

(** Whether [a] and [b] are one type grouped otherwise, or alike, once the
    namespaces they are qualified in are set aside. *)
let same_arrows_unqualified a b = same_arrows (unqualified a) (unqualified b)

(** [regroup_as t g]: [t], with each function type in it grouped as the
    corresponding one in [g] groups it, [t]'s spelling kept elsewhere (the
    namespaces it is qualified in).  For [t] and [g] that
    {!same_arrows_unqualified}. *)
let rec regroup_as : type p. p Type.t -> p Type.t -> p Type.t =
 fun t g ->
  match (t, g) with
  | In_namespace (n, a), _ -> In_namespace (n, regroup_as a g)
  | _, In_namespace (_, b) -> regroup_as t b
  | Entity_application (h, xs, vs), Entity_application (_, ys, _) when List.compare_lengths xs ys = 0 ->
    Entity_application (h, List.map2 regroup_as xs ys, vs)
  | Function _, Function _ -> g
  | _ -> t

(** [t] respelled as [site] spells its arrows, or [None] where that
    changes nothing. *)
let respell_arrows site t =
  let spelled = spell_arrows site t in
  if spelled = t then None else Some spelled

(** Every type variable [t] names, under the name each is written. *)
let variable_names t =
  let acc = ref Names.Id.Set.empty in
  ignore
    (exists
       (fun t ->
         (match t with
          | Variable (Index (_, Some n) | Named n) -> acc := Names.Id.Set.add n !acc
          | Variable (Index (i, None)) -> acc := Names.Id.Set.add (Core.Positional.id i) !acc
          | _ -> ());
         false )
       t );
  !acc

(** [t] without the spelling a parameter declaration adds: a reference,
    [const], or [std::type_identity_t]. *)
let rec strip_param_spelling : type p. p Type.t -> p Type.t = function
  | Non_deduced t | Const t | Reference (_, t) -> strip_param_spelling t
  | t -> t

(** [agree_modulo ~wild a b] -- [a] and [b] are one type, a node [wild]
    holds of, on either side, standing for whatever the other side has
    there.  [const], references and namespace qualification are not
    compared; arrows are compared curried. *)
let agree_modulo : type p. wild:(p Type.t -> bool) -> p Type.t -> p Type.t -> bool =
 fun ~wild a b ->
  let rec go (a : p Type.t) (b : p Type.t) =
    wild a || wild b
    ||
    match (a, b) with
    | (Const a | Reference (_, a) | In_namespace (_, a)), b | b, (Const a | Reference (_, a) | In_namespace (_, a)) -> go a b
    | Entity_application (r, xs, _), Entity_application (r', ys, _) -> Names.GlobRef.CanOrd.equal r r' && all xs ys
    | Named (n, xs), Named (n', ys) -> Names.Id.equal n n' && all xs ys
    | External (n, xs), External (n', ys) -> String.equal n n' && all xs ys
    | Variant (k, xs), Variant (k', ys) -> k = k' && all xs ys
    | (Shared_pointer a, Shared_pointer b | Pointer a, Pointer b) -> go a b
    | Apply (h, xs), Apply (h', ys) -> go h h' && all xs ys
    | Member (a, n), Member (b, n') -> Names.Id.equal n n' && go a b
    | (Function _ as a), (Function _ as b) -> (
      match (spell_arrows Through_tvar a, spell_arrows Through_tvar b) with
      | Function ([d], c), Function ([d'], c') -> go d d' && go c c'
      | a, b -> a = b )
    | a, b -> a = b
  and all xs ys = List.compare_lengths xs ys = 0 && List.for_all2 go xs ys in
  go a b

(** [deduce ~unknown pattern actual]: C++'s template argument deduction of
    the variables [unknown] holds of, by matching [pattern] (a parameter as
    its callee declares it, its variables by index) against [actual] (the
    type of the argument passed): each variable at its first binding.  A
    position the two spell differently binds nothing, and a variable under
    [Non_deduced] or only in a result is not deduced, as in C++.  Arrows are
    compared curried, as a type variable spells them. *)
let deduce : type p. unknown:(int -> bool) -> p Type.t -> p Type.t -> (int * p Type.t) list =
 fun ~unknown pattern actual ->
  let found = ref [] in
  let rec go (p : p Type.t) (a : p Type.t) =
    let strip : p Type.t -> p Type.t = function Const t | Reference (_, t) -> t | t -> t in
    match (strip p, strip a) with
    | Variable (Index (i, _)), a when unknown i -> if not (List.mem_assoc i !found) then found := !found @ [(i, a)]
    | (Const _ | Reference _), _ | _, (Const _ | Reference _) -> go (strip (strip p)) (strip (strip a))
    | In_namespace (_, p), a | p, In_namespace (_, a) -> go p a
    | Entity_application (r, ps, _), Entity_application (r', xs, _) when Names.GlobRef.CanOrd.equal r r' -> all ps xs
    | Named (n, ps), Named (n', xs) when Names.Id.equal n n' -> all ps xs
    | External (n, ps), External (n', xs) when String.equal n n' -> all ps xs
    | Variant (k, ps), Variant (k', xs) when k = k' -> all ps xs
    | (Shared_pointer p, Shared_pointer a | Pointer p, Pointer a) -> go p a
    | Apply (h, ps), Apply (h', xs) -> go h h'; all ps xs
    | (Function _ as p), (Function _ as a) -> (
      match (spell_arrows Through_tvar p, spell_arrows Through_tvar a) with
      | Function ([d], c), Function ([d'], c') -> go d d'; go c c'
      | _ -> () )
    | _ -> ()
  and all ps xs = if List.compare_lengths ps xs = 0 then List.iter2 go ps xs in
  go pattern actual;
  !found
