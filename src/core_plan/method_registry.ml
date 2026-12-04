(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Method registry: pre-scans the full extraction structure to identify which
    functions should become methods on eponymous inductive types.

    It runs before any C++ code is emitted, from {!Driver.Program_facts} and
    {!Emit.Files.prepare_structure}, building a table that maps function [GlobRef.t]
    values to their [method_info] records.

    The overall flow is:
    + [create] iterates every module in the Core.Program.t.
    + For each module, it finds the eponymous inductive (if any): the
      inductive whose lowercase name matches the module name.
    + For each function in that module (and wrapper modules), it checks
      whether the function's type has the eponymous type as an argument.
    + It verifies the function body is safe (no bare [return this]).
    + After all methods are found, [compute_returns_any] checks which methods
      have return types that need to be erased to [std::any].

    See method_registry.mli for the full interface documentation. *)

open Util
open Names
open Base.Table
open Base.Common

(** Metadata for a function that has been promoted to a method. *)
type method_info = {
  epon_ref : GlobRef.t;
  this_pos : int;
  ind_tvar_positions : int list;
  returns_any : bool;
  arity : int;
      (** Number of value parameters the method takes, receiver included.  [0]
          when the registration site had no type to count from.  Consumers use
          it to build a lambda of the right shape when the method is passed
          around as a function value. *)
}

(** A method candidate: (func_ref, body, type, this_pos). *)
type method_candidate = GlobRef.t * Core.Expr.t * Core.Type.t * int

(** Tables keyed by a global's canonical name.  Being a method is a property
    of the definition, so it holds under every name the definition is reached
    by: [U.f] for [Module U := T] is [T]'s method [f]. *)
module RefTbl = Core.Ref.Can.Tbl

(** The method registry: maps function refs to method info and stores
    candidates. *)
type t = {
  methods : method_info RefTbl.t;
  (* Reverse index: inductive GlobRef -> list of method candidates. Populated
     during pre-scan so cpp.ml doesn't need to re-collect. *)
  candidates : method_candidate list Core.Ref.User.Tbl.t;
}

(** {2 Return type helpers} *)

(** Check if the return type of a Core arrow type contains [ref].

    Used to determine whether [replace_return_this_stmt] will be applied during
    method generation: when the return type contains the eponymous inductive
    reference, the C++ return type will contain [shared_ptr], and
    [replace_return_this_stmt] will convert [return this] to
    [return shared_from_this()]. *)
let core_return_type_has_ref ref ty =
  let rec get_return = function
    | Core.Type.Arrow {result = rest; _} -> get_return rest
    | t -> t
  in
  let ret = get_return ty in
  let rec contains = function
    | Core.Type.Global_app {head = r; type_arguments = args; _} ->
      globref_equal r ref
      || List.exists contains args
    | Core.Type.Arrow {parameter = a; result = b} -> contains a || contains b
    | Core.Type.Meta { contents = Some t } -> contains t
    | _ -> false
  in
  contains ret

(** {2 A method's variables} *)

(* See [method_registry.mli]. *)
type renumbering = {
  rename : int -> int;
  extra : int list;
  renamed : bool;
}

(* The function's variables mapped to canonical positions: the inductive's
   to 1..num_ind_vars, at the positions the receiver's type gives them, the
   function's own to num_ind_vars+1, num_ind_vars+2, ...  For a method of
   another module's inductive the function may number them differently.

   Example: fold_left has type (A -> B -> A) -> list B -> A -> A where
   A=Tvar1 (accumulator), B=Tvar2 (list element).  list<B> uses Tvar2, so
   Tvar2 -> 1; Tvar1 is the function's own and becomes position 2, its
   template parameter T1. *)
let renumbering ~num_ind_vars ~this_pos ty =
  let all_args, _ = Base.Type_util.get_args_and_ret [] ty in
  let ind_tvar_map =
    match List.nth_opt all_args this_pos with
    | Some (Core.Type.Global_app {head; type_arguments = tvar_args; _}) ->
      (* The struct's promoted parameters lead its variables
         ({!Base.Table.ind_promoted_params}): the receiver's type arguments
         are the ones after them.  Only entries whose destination is one of
         the inductive's variables: a parameter extraction killed (a
         phantom), or an index the struct declares nothing for, maps past
         them, and is the function's own instead. *)
      let promoted =
        match head with GlobRef.IndRef (kn, _) -> List.length (Base.Table.ind_promoted_params kn) | _ -> 0
      in
      List.filter
        (fun (_, dst) -> dst <= num_ind_vars)
        (List.concat
           (List.mapi
              (fun pos t ->
                match Base.Table.type_var_of_arg t with
                | Some i -> [(i, promoted + pos + 1)]
                | None -> [] )
              tvar_args ) )
    | _ -> List.init num_ind_vars (fun i -> (i + 1, i + 1))
  in
  let ind_tvar_set = Base.Core_util.IntSet.of_list (List.map fst ind_tvar_map) in
  let extra =
    List.filter (fun i -> not (Base.Core_util.IntSet.mem i ind_tvar_set))
      (Base.Core_util.IntSet.elements (Base.Core_util.core_tvars ty))
  in
  let renamed = (not (List.for_all (fun (src, dst) -> src = dst) ind_tvar_map)) || extra <> [] in
  let full = ind_tvar_map @ List.mapi (fun i orig -> (orig, num_ind_vars + 1 + i)) extra in
  let rename i =
    match List.assoc_opt i full with
    | Some canonical -> canonical
    | None -> i
  in
  {rename; extra; renamed}

(* Solved metas are followed; a variable [rename] does not map stays put. *)
let renumber_type r ty =
  let rec go = function
    | Core.Type.Variable {rigidity = rigid; variable = i} ->
      Core.Type.Variable {rigidity = rigid; variable = r.rename i}
    | Core.Type.Variable_app {head = i; arguments = args} ->
      Core.Type.Variable_app {head = r.rename i; arguments = List.map go args}
    | Core.Type.Arrow {parameter = t1; result = t2} -> Core.Type.Arrow {parameter = go t1; result = go t2}
    | Core.Type.Global_app {head = g; type_arguments = args; index_arguments = e} ->
      Core.Type.Global_app {head = g; type_arguments = List.map go args; index_arguments = e}
    | Core.Type.Meta {contents = Some t} -> go t
    | t -> t
  in
  if r.renamed then go ty else ty

let renumber_body r body = if r.renamed then Base.Core_util.remap_tvars r.rename body else body

(** {2 Body safety check} *)

(** Check if a function body is safe to turn into a method.

    Background: when a function becomes a C++ method, its first argument is
    received via the [this] pointer (a raw pointer) rather than as a
    [std::shared_ptr]. If the function's body directly returns that first
    argument (a bare [Core.Expr.Bound_variable] in tail position), the generated C++ would produce
    [return this;], but [this] is a raw pointer and cannot be implicitly
    converted back to [std::shared_ptr<T>], causing a compilation error.

    This function returns [true] if the body is safe to transform.

    When [~ret_has_shared_epon] is [true], the function is considered safe even
    if it returns [this] directly, because [replace_return_this_stmt] (in
    [gen_single_method]) will convert [return this] to
    [return shared_from_this()].  This flag should be set when the Core return
    type contains the eponymous inductive wrapped in [shared_ptr].

    Note: we only check for DIRECT returns of the first argument. Using the
    first argument for field access (record projection), match dispatch, or
    passing to other methods is fine: those translate to [this->field],
    [this->v()], and [this->method()] respectively, none of which require
    converting [this] back to [shared_ptr].

    The check works by: 1. Stripping outer lambdas to find the inner body and
    computing the de Bruijn index of the first argument. 2. Recursing through
    tail positions (match branches, let bodies, fixpoint bodies, coercion
    wrappers) to see if any tail position is a bare [Core.Expr.Bound_variable] pointing at the
    first argument. 3. Special-casing top-level matches on the first argument
    (common pattern for destructors) — only the branches are checked, not the
    scrutinee itself (which is obviously the first argument but is used for
    dispatch, not returned). *)
let body_safe_for_method ?(this_pos = 0) ?(ret_has_shared_epon = false) body =
  (* Strip outer lambdas, counting them. The number of lambdas tells us the de
     Bruijn index of the outermost (first) argument: in [fun a b c -> body],
     argument [a] has index 3 inside [body]. *)
  let rec strip_lams n = function
    | Core.Expr.Lambda {body = b; _} -> strip_lams (n + 1) b
    | b -> (n, b)
  in
  let num_lams, inner = strip_lams 0 body in
  (* Argument at position [this_pos] (0-indexed, outermost first) has de Bruijn
     index [num_lams - this_pos].  When [this_pos = 0] this is [num_lams]
     (the outermost lambda).  For later positions (e.g. enum first arg
     skipped by [find_epon_arg_pos]) we check the correct inductive
     argument. *)
  let target_db = num_lams - this_pos in
  (* Check if [Core.Expr.Bound_variable target_db] appears as a direct return value in the AST. A
     "direct return" means the expression IS just [Core.Expr.Bound_variable] (not wrapped in
     [Core.Expr.Apply], [Core.Expr.Construct], etc.). We recurse through match branches, let bodies,
     and fixpoints to find all result positions.

     [depth] tracks additional binders introduced inside the body (e.g. match
     branch bindings, let bindings) that shift the de Bruijn index of the target
     argument. *)
  let rec returns_target depth = function
    | Core.Expr.Bound_variable {index = i; _} -> i = target_db + depth
    | Core.Expr.Match {scrutinee = scrut; branches; _} ->
      (* Also check the scrutinee when it is itself a match expression.
         If the target argument can flow out of the scrutinee (e.g.
         [match (match c with Blue => s) with ...]), then [s] becomes [this]
         inside the IIFE that wraps the inner match, causing a type error
         when the IIFE deduces [shared_ptr<T>] from other branches. *)
      returns_target depth scrut
      || Array.exists
           (fun {Core.Match.Branch.binders = ids; body = branch_body; _} ->
             let n_bindings = List.length ids in
             returns_target (depth + n_bindings) branch_body )
           branches
    | Core.Expr.Let {body = b; _} -> returns_target (depth + 1) b
    | Core.Expr.Coerce {value = a; _}
    | Core.Expr.Boxed_value {value = a; _}
    | Core.Expr.Lambda_group_barrier {value = a; _} ->
      returns_target depth a
    (* All other forms (Core.Expr.Apply, Core.Expr.Construct, Core.Expr.Lambda, etc.) produce a NEW value, not a
       bare return of the argument. So they're safe. *)
    | _ -> false
  in
  (* Check the inner body. Three cases: *)
  match inner with
  | Core.Expr.Match {scrutinee = Core.Expr.Bound_variable {index = scrut_idx; _};
                     branches; _} when scrut_idx = target_db ->
    (* Case 1: Top-level match on first arg (e.g. [match xs with ...]). Only
       check branches, not the scrutinee: the scrutinee is the first argument
       but is used for dispatch, not directly returned. *)
    not
      (Array.exists
         (fun {Core.Match.Branch.binders = ids; body = branch_body; _} ->
           let n_bindings = List.length ids in
           returns_target n_bindings branch_body )
         branches )
    || ret_has_shared_epon
  | Core.Expr.Fixpoint rec_group | Core.Expr.Cofixpoint rec_group ->
    let fix_idx = rec_group.selected and funs = Core.Recursion.Group.bodies rec_group in
    (* Case 2: Top-level fixpoint (recursive function). Check the body of the
       fixpoint at [fix_idx]. The fixpoint array introduces [n_funs] additional
       binders (the mutually recursive functions). *)
    let n_funs = Array.length funs in
    let fix_body = funs.(fix_idx) in
    let fix_lams, fix_inner = strip_lams 0 fix_body in
    let fix_target_db = target_db + n_funs + fix_lams in
    ( match fix_inner with
    | Core.Expr.Match {scrutinee = Core.Expr.Bound_variable {index = scrut_idx; _};
                       branches; _} when scrut_idx = fix_target_db ->
      not
        (Array.exists
           (fun {Core.Match.Branch.binders = ids; body = branch_body; _} ->
             let n_bindings = List.length ids in
             returns_target (n_funs + fix_lams + n_bindings) branch_body )
           branches )
      || ret_has_shared_epon
    | _ -> not (returns_target n_funs fix_body) || ret_has_shared_epon )
  | _ ->
    (* Case 3: Any other body shape — check if the target appears in any tail
       position. *)
    not (returns_target 0 inner) || ret_has_shared_epon

(** {2 Eponymous-type helpers} *)

(** Find the eponymous inductive in a module's declarations.

    An inductive is "eponymous" when its lowercase name matches the module name
    (also lowercased). For example, module [List] has eponymous inductive
    [list], module [Nat] has eponymous inductive [nat].

    Type-class inductives are excluded because they become C++ concepts rather
    than structs, so attaching methods to them does not apply.

    Only searches [Core.Module.Structure_item.Declaration (Core.Decl.Inductive
    ...)] entries at the current level; does not recurse into sub-modules. *)
let find_eponymous_inductive module_name_str decls =
  let lowercase_module = String.lowercase_ascii module_name_str in
  List.find_map
    (fun (_l, se) ->
      match se with
      | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
        (* A single Core.Decl.Inductive may have multiple packets (mutual inductives). Check
           each packet's name against the module name. *)
        let rec find_in_packets i =
          if i >= Array.length ind.packets then
            None
          else
            let _p = ind.packets.(i) in
            let ind_ref = GlobRef.IndRef (kn, i) in
            let ind_name = Base.Common.pp_global_name Type ind_ref in
            if String.lowercase_ascii ind_name = lowercase_module then
              match
                ind.kind
              with
              | Core.Inductive.Kind.Type_class _ ->
                None (* Type classes become concepts, not methods *)
              | Core.Inductive.Kind.Record _ -> Some ind_ref (* Eponymous record *)
              | _ -> Some ind_ref (* Eponymous inductive *)
            else
              find_in_packets (i + 1)
        in
        find_in_packets 0
      | _ -> None )
    decls

(** Find the position of the first argument matching an eponymous type.

    Walks the curried arrow type [T1 -> T2 -> ... -> Tn -> R], checking each
    [Ti] to see if it is [Core.Type.Global_app(epon_ref, tvar_args, _)].

    Returns [Some (pos, ind_tvar_positions)] where:
    - [pos] is the 0-based argument index that will become [this].
    - [ind_tvar_positions] lists which of the function's type variables are used
      as type parameters of the inductive at that argument position. These are
      already deducible from the receiver type and can be omitted from the
      method's template parameters.

    Example: for [app : forall A, list A -> list A -> list A]:
    - The type is [Core.Type.Arrow(Core.Type.Global_app(list, [Core.Type.Variable 1], _), Core.Type.Arrow(..., ...))].
    - [Core.Type.Global_app]'s first arg matches [epon_ref], so [pos = 0].
    - [tvar_args = [Core.Type.Variable 1]], so [ind_tvar_positions = [0]] (Core.Type.Variable 1 maps to
      0-based index 0 in the type parameter list). *)
let find_epon_arg_pos epon_ref ty =
  let rec aux pos = function
    | Core.Type.Arrow {parameter = Core.Type.Global_app {head = arg_ref; type_arguments = tvar_args; _}; result = rest}
      when globref_equal arg_ref epon_ref ->
      (* The parameters the struct declares a variable for: not one
         extraction killed (a phantom), which the method declares itself
         ({!renumbering}). *)
      let nparams = match epon_ref with
        | GlobRef.IndRef (kn, _) ->
          (match get_ind_num_param_vars_opt kn with Some n -> n | None -> List.length tvar_args)
        | _ -> List.length tvar_args
      in
      let param_tvar_args = List.firstn (min nparams (List.length tvar_args)) tvar_args in
      let ind_tvar_positions =
        List.filter_map
          (fun t -> Option.map (fun i -> i - 1) (Base.Table.type_var_of_arg t))
          param_tvar_args
      in
      Some (pos, ind_tvar_positions)
    | Core.Type.Arrow {result = rest; _} -> aux (pos + 1) rest
    | _ -> None
  in
  aux 0 ty

(** {2 Multi-inductive heuristic helpers} *)

(** Find all non-typeclass, non-custom, non-enum, non-mutual inductives in a
    module's declarations.  Returns a list of [GlobRef.t] for each eligible
    inductive packet. *)
let find_all_module_inductives decls =
  List.concat_map (fun (_l, se) ->
    match se with
    | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
      let is_mutual = Array.length ind.packets > 1 in
      List.init (Array.length ind.packets) (fun i ->
        let p = ind.packets.(i) in
        let ind_ref = GlobRef.IndRef (kn, i) in
        if is_custom ind_ref || is_mutual then None
        else match ind.kind with
          | Core.Inductive.Kind.Type_class _ -> None
          | Core.Inductive.Kind.Record _ -> None     (* Records have their own eponymous merging *)
          | Core.Inductive.Kind.Coinductive -> None  (* Coinductives use lazy eval, methods
                                    would capture this in closures *)
          | _ ->
            if Base.Table.is_enum_inductive ind_ref then None
            else if Array.length p.constructor_argument_types = 0 then None
                   (* Empty types have no constructors — can't instantiate *)
            else Some ind_ref
      ) |> List.filter_map Fun.id
    | _ -> []
  ) decls

(** Count how many times [ind_ref] appears in a type expression. *)
let rec count_type_occurrences ind_ref ty =
  match ty with
  | Core.Type.Global_app {head = r; type_arguments = args; _} ->
    (if globref_equal r ind_ref then 1 else 0)
    + List.fold_left (fun acc a -> acc + count_type_occurrences ind_ref a) 0 args
  | Core.Type.Arrow {parameter = t1; result = t2} ->
    count_type_occurrences ind_ref t1 + count_type_occurrences ind_ref t2
  | Core.Type.Meta { contents = Some t } -> count_type_occurrences ind_ref t
  | _ -> 0

(** Find the 0-based position of the first input argument matching [ind_ref].
    Returns [None] if [ind_ref] does not appear in any argument position. *)
let find_first_input_pos ind_ref ty =
  let rec aux pos = function
    | Core.Type.Arrow {parameter = arg; result = rest} ->
      if count_type_occurrences ind_ref arg > 0 then Some pos
      else aux (pos + 1) rest
    | _ -> None
  in
  aux 0 ty

(** Given a list of candidate inductives and a function type, pick the best
    inductive to host this function as a method.

    Heuristic: most type-signature occurrences wins.  Tiebreak: earliest
    input-argument position.  Returns [None] if no inductive appears. *)
let find_best_inductive ind_refs ty =
  let scored = List.filter_map (fun ind_ref ->
    let count = count_type_occurrences ind_ref ty in
    if count = 0 then None
    else
      let input_pos = match find_first_input_pos ind_ref ty with
        | Some p -> p
        | None -> max_int  (* appears only in return type *)
      in
      Some (ind_ref, count, input_pos)
  ) ind_refs in
  match scored with
  | [] -> None
  | _ ->
    let best = List.fold_left (fun ((_, c1, p1) as a) ((_, c2, p2) as b) ->
      if c2 > c1 then b
      else if c2 = c1 && p2 < p1 then b
      else a
    ) (List.hd scored) (List.tl scored) in
    let (ind_ref, _, _) = best in
    Some ind_ref

(** {2 Internal: registration helpers} *)

(** Does an argument of this type reach C++ as a parameter?  An erased one
    does not, one a declaration drops has nothing to pass -- [void], [unit],
    or a content-free singleton such as the [ST.Refs] a program is
    polymorphic in ({!Base.Type_util.declaration_drops_binder}) -- and an
    instance is either a template parameter or skipped outright: the ones the
    method's own parameter list filters out. *)
let arg_reaches_cpp d =
  (not (Base.Core_util.is_erased_type d))
  && (not (Base.Type_util.declaration_drops_binder d))
  && not (Base.Type_util.core_type_is_instance d)

(** Number of value parameters in a curried Core type: the arrows whose domain
    reaches C++ as a parameter. *)
let core_value_arity ty =
  List.length (List.filter arg_reaches_cpp (Base.Type_util.core_domains ty))

(** [pos] counted among the arguments C++ is given, rather than among all the
    arrows of the Core type.

    {!find_epon_arg_pos} answers in Core numbering, which is what reading the
    body wants -- a de Bruijn index is a Core notion.  A call site is C++, and
    the two numberings drift apart the moment an argument is erased: a helper
    taking a [ReSum] dictionary and then its event has its receiver at Core
    position 1 and at C++ position 0, and a printer told 1 reaches past the
    receiver for it. *)
let cpp_arg_pos ty pos =
  let doms = Base.Type_util.core_domains ty in
  List.length
    (List.filter arg_reaches_cpp (List.filteri (fun i _ -> i < pos) doms))

(** Add a method entry to the hashtable. [returns_any] is initialized to [false]
    and computed in a separate pass after all methods are found. *)
let register_into
    ?(arity = 0)
    tbl
    (func_ref : GlobRef.t)
    (epon_ref : GlobRef.t)
    (this_pos : int)
    ~(ind_tvar_positions : int list) =
  RefTbl.replace
    tbl
    func_ref
    {
      epon_ref;
      this_pos;
      ind_tvar_positions;
      returns_any = false;
      (* computed later by [compute_returns_any] *)
      arity;
    }

(** {2 Methods of a top-level inductive}

    An inductive declared at the top level of a file is rendered at C++ global
    scope, while the file's other functions go into the file's module struct,
    which is emitted after every global-scope type.  An inline method body can
    therefore name neither the file's type aliases nor those of its functions
    that are not methods of the same type: both are declared further down.
    [write_reg : regfile -> reg -> register_value -> ...], whose body calls
    [replace_nth], would name both before their declarations ([regfile] and
    [State::replace_nth] undeclared).

    A call to a method of any type is fine: it is rendered on the receiver,
    and [Structure] orders the receiver's struct before the caller's.
    Only a call to a function that is a method of nothing reaches into the
    file's struct.

    Two places promote a top-level inductive's sibling functions, and both
    apply the rule about calls with these helpers: the pre-scan
    ([register_methods_for_epon ~top_level_siblings], settled in [create]
    once every inductive's methods are known) and the render-time lookup in
    [Emit.Entities].  Functions whose types name a module type alias are kept out
    at both places too. *)

(** [file_calls modpath decls body]: the functions defined by the file
    [modpath] among [decls] that [body] refers to.  A function with inline
    custom extraction is left out: it is spelled at the call site ([andb] as
    [&&]) and never names the file's struct. *)
let file_calls modpath decls =
  let terms : unit Core.Ref.User.Tbl.t = Core.Ref.User.Tbl.create 16 in
  let add r =
    if
      ModPath.equal (modpath_of_r r) modpath
      && not (Base.Table.is_any_inline_custom r)
    then Core.Ref.User.Tbl.replace terms r ()
  in
  List.iter
    (fun (_l, se) ->
      match se with
      | Core.Module.Structure_item.Declaration d ->
        List.iter (fun (fd : Core.Recursion.Definition.t) -> add fd.entity) (Base.Core_util.term_defs d)
      | _ -> () )
    decls;
  fun body ->
    let acc = ref [] in
    Core_passes.Modutil.ast_iter_references
      (fun r -> if Core.Ref.User.Tbl.mem terms r then acc := r :: !acc)
      (fun _ -> ())
      (fun _ -> ())
      body;
    !acc

(** Keep a candidate only if every file function it calls ([calls]) is itself
    kept, is already a method of some type ([already_method]), or is the
    candidate.  Dropping one candidate can strand another, hence the
    fixpoint. *)
let settle_file_calls ~already_method ~calls ~ref_of cands =
  let rec settle kept =
    let still_kept =
      List.filter
        (fun c ->
          List.for_all
            (fun callee ->
              globref_equal callee (ref_of c)
              || already_method callee
              || List.exists (fun k -> globref_equal (ref_of k) callee) kept )
            (calls c) )
        kept
    in
    if List.length still_kept = List.length kept then kept
    else settle still_kept
  in
  settle cands

(** The receiver position of function [func]'s [body : ty] as a method of
    [epon_ref], and the inductive's type variables among its parameters, when
    it may be one.  Not where reuse would consume the receiver: a method's
    [this] is borrowed, and where [func] reuses ({!Base.Table.should_reuse}) a
    shared variant's match rebuilds into the matched value's own block, which
    only an owned parameter can give up. *)
let method_receiver ~func epon_ref body ty =
  match find_epon_arg_pos epon_ref ty with
  | Some (pos, _) as r
    when body_safe_for_method ~this_pos:pos
           ~ret_has_shared_epon:(core_return_type_has_ref epon_ref ty)
           body ->
    let params, inner = Base.Core_util.collect_lams body in
    let consumed () =
      Base.Table.should_reuse func && Base.Table.is_shared_variant epon_ref
      && Escape.is_reuse_scrutinee (List.length params - pos) inner
    in
    if consumed () then None else r
  | _ -> None

(** Whether the function qualifies as a method of the inductive, without
    registering anything. *)
let would_register ~func epon_ref body ty = Option.has_some (method_receiver ~func epon_ref body ty)

(** Top-level sibling candidates, each with the file functions it calls and
    the registration to run if it is kept.  Collected by
    [register_methods_for_epon ~top_level_siblings] and settled in [create],
    where every other method is already registered. *)
let deferred_top_level :
    (GlobRef.t * GlobRef.t list * (unit -> unit)) list ref =
  ref []

(** Register all eligible methods for a given eponymous type from a list of
    declarations.

    A function is eligible if: 1. It is in the same module as the eponymous type
    (or in a wrapper module, or [~cross_module:true] is set), and, when every
    file is its own output, in the same file. 2. Its body passes
    [body_safe_for_method]. 3. Its type has the eponymous type as an argument
    (found by [find_epon_arg_pos]).

    Module matching:
    - [~cross_module:false] (default): only functions in the same [ModPath] as
      the eponymous type are considered.
    - [~wrapper_module_name:Some name]: also allows functions from modules whose
      last path component matches [name] (case-insensitive, prefix match). This
      handles "wrapper modules" where e.g. module [ListAux] contains additional
      functions for [list].
    - [~cross_module:true]: allows any module. Used when registering methods
      from parent-level declarations that reference the eponymous type.

    Custom types and enum-only inductives are excluded: custom types have
    user-provided C++ implementations, and enums are rendered as [enum class]
    values with no struct to attach methods to. *)
let register_methods_for_epon
    tbl
    cands
    ?(cross_module = false)
    ?(wrapper_module_name : string option = None)
    ?(top_level_siblings = false)
    epon_ref
    decls =
  if is_custom epon_ref || Base.Table.is_enum_inductive epon_ref then
    ()
  else
    let epon_modpath = modpath_of_r epon_ref in
    (* Check if a function reference [r] comes from a wrapper module. *)
    let from_wrapper_module r =
      match wrapper_module_name with
      | None -> false
      | Some name ->
        let func_mp = modpath_of_r r in
        let lc_name = String.lowercase_ascii name in
        (* Prefix match: "listaux" starts with "list" *)
        let name_matches mp_name =
          mp_name = lc_name
          || String.length mp_name > String.length lc_name
             && String.sub mp_name 0 (String.length lc_name) = lc_name
        in
        ( match func_mp with
        | MPdot (_, lbl) ->
          name_matches (String.lowercase_ascii (Id.to_string lbl))
        | MPfile dp ->
          ( match DirPath.repr dp with
          | id :: _ -> name_matches (String.lowercase_ascii (Id.to_string id))
          | [] -> false )
        | _ -> false )
    in
    (* Where every file is its own output, a method is emitted with its type,
       so a function from another file would carry that file's dependencies
       into the type's header: [ZArith_dec.Z_le_dec], a "wrapper" of [Z] by
       its name, calls [BinInt], which itself includes [BinNums]. *)
    let same_file r =
      (not (Base.Table.modular ()))
      || ModPath.equal (base_mp (modpath_of_r r)) (base_mp epon_modpath)
    in
    let same_module r =
      same_file r
      && ( cross_module
         || from_wrapper_module r
         || ModPath.equal (modpath_of_r r) epon_modpath )
    in
    (* Collect inductives defined AFTER the eponymous type. Methods referencing
       these would cause forward reference errors in C++. *)
    let forward_inductives = ref [] in
    let seen_epon = ref false in
    List.iter
      (fun (_l, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = fwd_kn; definition = fwd_ind}) ->
          Array.iteri
            (fun j _p ->
              let fwd_ref = GlobRef.IndRef (fwd_kn, j) in
              if globref_equal fwd_ref epon_ref then
                seen_epon := true
              else if !seen_epon then
                forward_inductives := fwd_ref :: !forward_inductives )
            fwd_ind.packets
        | _ -> () )
      decls;
    let fwd_refs = !forward_inductives in
    let refs_any excluded =
      let rec check ty =
        match ty with
        | Core.Type.Global_app {head = r; type_arguments = args; _} ->
          List.exists (globref_equal r) excluded || List.exists check args
        | Core.Type.Arrow {parameter = t1; result = t2} -> check t1 || check t2
        | Core.Type.Meta {contents = Some t} -> check t
        | _ -> false
      in
      check
    in
    let refs_forward = refs_any fwd_refs in
    (* A method is written inside its type's struct, where none of the
       module's type aliases is declared yet: at the top level of a file the
       struct is at C++ global scope, ahead of the file's module struct, and
       in a nested module it is a member written ahead of them.  So a function
       whose type names one stays a function -- in a nested module, as the
       module's frame already keeps it ({!Unit_plan.Module_frame.method_candidates}).
       Registering it here as well would write its calls as calls of a
       method of an eponymous record that the record never gets, and give a
       function of an eponymous inductive to it as a method naming an alias
       declared after it.  [~top_level_siblings]: the inductive is declared
       at the top level of a file.  An inline method body can name neither
       the file's type aliases nor its non-method functions: both are
       declared further down.  [write_reg : regfile -> reg -> register_value
       -> ...], whose body calls [replace_nth], would name both undeclared
       ([regfile] and [State::replace_nth]); the rule about calls is below.
       A wrapper module's aliases are written at its own turn, after the type
       too: [Cell.get : cell -> idx], [idx] declared in [Cell]. *)
    let module_aliases =
      List.filter_map
        (fun (_l, se) ->
          match se with
          | Core.Module.Structure_item.Declaration (Core.Decl.Type_alias {entity = r; _})
            when (ModPath.equal (modpath_of_r r) epon_modpath || from_wrapper_module r)
                 && not (Base.Table.is_any_inline_custom r) ->
            Some r
          | _ -> None )
        decls
    in
    let refs_alias = refs_any module_aliases in
    (* Helper to add a candidate to both the method table and candidates
       table *)
    let add_candidate r body ty pos ind_tvar_positions =
      register_into ~arity:(core_value_arity ty) tbl r epon_ref
        (cpp_arg_pos ty pos) ~ind_tvar_positions;
      let existing =
        match Core.Ref.User.Tbl.find_opt cands epon_ref with
        | Some l -> l
        | None -> []
      in
      (* Dedup by function reference: the same top-level function can be
         visited more than once (parent decls overlap module decls), and the
         candidate list must not emit it twice. *)
      if not (List.exists (fun (r', _, _, _) -> globref_equal r' r) existing)
      then
        Core.Ref.User.Tbl.replace cands epon_ref (existing @ [(r, body, ty, pos)])
    in
    let pending = ref [] in
    let consider r body ty pos ind_tvar_positions =
      if top_level_siblings then
        pending := (r, body, ty, pos, ind_tvar_positions) :: !pending
      else add_candidate r body ty pos ind_tvar_positions
    in
    List.iter
      (fun (_l, se) ->
        match se with
        | Core.Module.Structure_item.Declaration d ->
          List.iter
            (fun {Core.Recursion.Definition.entity = r; body = body; type_ = ty} ->
              if same_module r && not (refs_forward ty) && not (refs_alias ty)
              then
                match method_receiver ~func:r epon_ref body ty with
                | Some (pos, ind_tvar_positions) ->
                  consider r body ty pos ind_tvar_positions
                | _ -> () )
            (Base.Core_util.term_defs d)
        | _ -> () )
      decls;
    if top_level_siblings then begin
      let calls = file_calls epon_modpath decls in
      List.iter
        (fun (r, body, ty, pos, ind_tvar_positions) ->
          deferred_top_level :=
            ( r,
              calls body,
              fun () -> add_candidate r body ty pos ind_tvar_positions )
            :: !deferred_top_level )
        (List.rev !pending)
    end

(** Register methods for ALL inductives in a module, assigning each function
    to its best-matching inductive based on type-signature occurrences.

    Unlike [register_methods_for_epon] which only considers one target inductive,
    this function considers all non-typeclass, non-custom inductives in the module
    and uses [find_best_inductive] to pick the best one for each function. *)
let register_methods_for_all_inductives tbl cands ind_refs decls =
  (* Collect type aliases (Core.Decl.Type_alias) defined in this module. Methods on nested
     inductives can't reference these because the type alias may not be
     visible from inside the inductive's struct definition.  Inline-custom
     types (typed mappings) are excluded: they generate Core.Decl.Type_alias
     entries but expand to inline C++ code, so they don't create real type
     aliases that would cause visibility problems. *)
  let module_type_aliases =
    List.filter_map (fun (_l, se) ->
      match se with
      | Core.Module.Structure_item.Declaration (Core.Decl.Type_alias {entity = r; _})
        when not (Base.Table.is_any_inline_custom r) -> Some r
      | _ -> None
    ) decls
  in
  (* Collect forward-reference sets for each inductive *)
  let forward_sets = List.map (fun ind_ref ->
    let fwd = ref [] in
    let seen = ref false in
    List.iter (fun (_l, se) ->
      match se with
      | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
        Array.iteri (fun j _p ->
          let r = GlobRef.IndRef (kn, j) in
          if globref_equal r ind_ref then
            seen := true
          else if !seen then
            fwd := r :: !fwd
        ) ind.packets
      | _ -> ()
    ) decls;
    (ind_ref, !fwd)
  ) ind_refs in
  let find_forward_refs ind_ref =
    List.find_map (fun (r, fwd) ->
      if globref_equal r ind_ref then Some fwd
      else None
    ) forward_sets
  in
  (* Check if a type references any excluded refs: forward inductives
     relative to [ind_ref], or module type aliases. *)
  let refs_excluded_for ind_ref ty =
    let fwd_refs = match find_forward_refs ind_ref with
      | Some l -> l | None -> []
    in
    let excluded = module_type_aliases @ fwd_refs in
    let rec check = function
      | Core.Type.Global_app {head = r; type_arguments = args; _} ->
        List.exists (globref_equal r) excluded
        || List.exists check args
      | Core.Type.Arrow {parameter = t1; result = t2} -> check t1 || check t2
      | Core.Type.Meta { contents = Some t } -> check t
      | _ -> false
    in check ty
  in
  let add_candidate ind_ref r body ty pos ind_tvar_positions =
    register_into ~arity:(core_value_arity ty) tbl r ind_ref
      (cpp_arg_pos ty pos) ~ind_tvar_positions;
    let existing = match Core.Ref.User.Tbl.find_opt cands ind_ref with
      | Some l -> l | None -> []
    in
    (* Dedup by function reference (see the note in [register_methods_for_epon]). *)
    if not (List.exists (fun (r', _, _, _) -> globref_equal r' r) existing) then
      Core.Ref.User.Tbl.replace cands ind_ref (existing @ [(r, body, ty, pos)])
  in
  (* Check if the receiver argument of type [best_ref] in [ty] has concrete
     type arguments. A function specialized to e.g. [tree nat] instead of
     [tree A] stays a free function rather than a method of the generic
     [tree] struct, whose members are written over its own parameters. *)
  let has_concrete_type_args best_ref ty =
    let rec find_arg pos = function
      | Core.Type.Arrow {parameter = Core.Type.Global_app {head = r; type_arguments = tvar_args; _}; result = _rest}
        when globref_equal r best_ref ->
        (* Check if any type arg is concrete (not a type variable) *)
        tvar_args <> [] &&
        List.exists (fun t ->
          match t with Core.Type.Variable _ -> false | _ -> true
        ) tvar_args
      | Core.Type.Arrow {result = rest; _} -> find_arg (pos + 1) rest
      | _ -> false
    in
    find_arg 0 ty
  in
  let process_func r body ty =
    match find_best_inductive ind_refs ty with
    | None -> ()
    | Some best_ref ->
      if refs_excluded_for best_ref ty then ()
      else if has_concrete_type_args best_ref ty then ()
      else
        match method_receiver ~func:r best_ref body ty with
        | Some (pos, ind_tvar_positions) ->
          add_candidate best_ref r body ty pos ind_tvar_positions
        | _ -> ()
  in
  List.iter (fun (_l, se) ->
    match se with
    | Core.Module.Structure_item.Declaration d ->
      List.iter
        (fun (fd : Core.Recursion.Definition.t) -> process_func fd.entity fd.body fd.type_)
        (Base.Core_util.term_defs d)
    | _ -> ()
  ) decls

(** {2 Pre-registration pass} *)

(** Pre-register all methods from the entire structure before code generation.
    This ensures that cross-module method calls (like [List.app] called from a
    different module) are recognized correctly during code generation.

    The scan has two levels of behavior controlled by [~at_top_level]:

    {b Top level} ([at_top_level = true]): For inductives at the actual top
    level of the extraction (e.g. stdlib's [list] which lives at file scope, not
    inside a module), sibling functions in the same file-level declarations are
    checked as method candidates. Additionally, functions in parent-level
    declarations that match a wrapper module naming pattern are also registered.

    {b Inside modules} ([at_top_level = false]): For inductives inside a
    [Core.Module.Structure_item.Module], the standard eponymous type detection applies: the module name
    is compared against inductive names, and functions within that module are
    checked.

    Both levels perform early enum detection (needed so that
    [register_methods_for_epon] can skip enum types), then recurse into
    sub-modules.

    [parent_decls] accumulates declarations from enclosing scopes, enabling
    cross-module method registration (e.g. a function in an outer module that
    takes an inner module's eponymous type). *)
let rec pre_register_methods_from_structure
    tbl
    cands
    ~at_top_level
    (parent_decls : (Id.t * Core.Module.Structure_item.t) list)
    (sel : (Id.t * Core.Module.Structure_item.t) list) : unit =
  (* Handle top-level inductives that may have sibling methods. *)
  if at_top_level then
    List.iter
      (fun (_l, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
          let is_mutual = Array.length ind.packets > 1 in
          Array.iteri
            (fun i p ->
              let ind_ref = GlobRef.IndRef (kn, i) in
              (* Early enum detection: we need to know which inductives are
                 enums before trying to register methods, because enum types
                 should not have methods attached. *)
              if (not (is_custom ind_ref)) && not is_mutual then
                if Base.Table.is_enum_inductive_packet ind i then
                  Base.Table.add_enum_inductive ind_ref;
              (* Skip type classes (C++ concepts) and standalone records.
                 Records have their own eponymous merging path and don't
                 support methods via the multi-inductive heuristic.
                 Registering methods on standalone records (like Q from
                 QArith) would generate method calls without definitions. *)
              match ind.kind with
              | Core.Inductive.Kind.Type_class _ | Core.Inductive.Kind.Record _ -> ()
              | _ ->
                (* Register methods from sibling declarations at this level. *)
                register_methods_for_epon
                  tbl
                  cands
                  ~top_level_siblings:true
                  ind_ref
                  sel;
                (* Also check parent-level declarations for wrapper module
                   functions (e.g. [ListAux.foo] taking a [list] argument). *)
                let ind_name = Base.Common.pp_global_name Type ind_ref in
                register_methods_for_epon
                  tbl
                  cands
                  ~wrapper_module_name:(Some ind_name)
                  ~top_level_siblings:true
                  ind_ref
                  parent_decls )
            ind.packets
        | _ -> () )
      sel;
  (* Process each declaration, recursing into sub-modules. *)
  List.iter
    (fun (l, se) ->
      match se with
      | Core.Module.Structure_item.Module m ->
        ( match m.expr with
        | Core.Module.Expr.Structure {path = _mp; items = inner_sel} ->
          (* Early enum detection for inductives inside this module. *)
          List.iter
            (fun (_l', se') ->
              match se' with
              | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn'; definition = ind'}) ->
                let is_mutual' = Array.length ind'.packets > 1 in
                Array.iteri
                  (fun i' p' ->
                    let ind_ref' = GlobRef.IndRef (kn', i') in
                    if (not (is_custom ind_ref')) && not is_mutual' then
                      if Base.Table.is_enum_inductive_packet ind' i' then
                        Base.Table.add_enum_inductive ind_ref' )
                  ind'.packets
              | _ -> () )
            inner_sel;
          (* Find ALL module-local inductives for method assignment. *)
          let all_ind_refs = find_all_module_inductives inner_sel in
          let module_name_str = Id.to_string l in
          if List.length all_ind_refs > 1 then
            (* Multiple inductives: use heuristic assignment *)
            register_methods_for_all_inductives tbl cands all_ind_refs inner_sel
          else (
            (* Single or no inductive: use existing eponymous logic *)
            match find_eponymous_inductive module_name_str inner_sel with
            | Some epon_ref ->
              (* Register methods from within the module. *)
              register_methods_for_epon tbl cands epon_ref inner_sel;
              (* Also register cross-module methods: functions in parent
                 declarations whose module name starts with the eponymous type
                 name. *)
              register_methods_for_epon
                tbl
                cands
                ~cross_module:true
                ~wrapper_module_name:(Some module_name_str)
                epon_ref
                parent_decls
            | None -> () );
          (* Recurse into the module's contents. Accumulate current-level
             declarations into [parent_decls] for nested modules. *)
          pre_register_methods_from_structure
            tbl
            cands
            ~at_top_level:false
            (parent_decls @ sel)
            inner_sel
        | Core.Module.Expr.Functor {parameter = _mbid; parameter_type = _mt; body} ->
          (* Recurse into functor bodies: they may contain modules with
             eponymous types. *)
          pre_register_methods_from_module_expr
            tbl
            cands
            (parent_decls @ sel)
            body
        | _ -> () )
      | _ -> () )
    sel

(** Recurse into module expressions (struct bodies and functor bodies) to find
    nested modules with eponymous types. *)
and pre_register_methods_from_module_expr
    tbl
    cands
    (parent_decls : (Id.t * Core.Module.Structure_item.t) list) = function
  | Core.Module.Expr.Structure {path = _mp; items = sel} ->
    pre_register_methods_from_structure
      tbl
      cands
      ~at_top_level:false
      parent_decls
      sel
  | Core.Module.Expr.Functor {parameter = _mbid; parameter_type = _mt; body} ->
    pre_register_methods_from_module_expr tbl cands parent_decls body
  | _ -> ()

(** {2 Compute returns_any for all registered methods} *)

(** After the full structure has been scanned for methods, determine which
    methods return [std::any] (erased indexed return types).

    In C++, when an inductive type has type parameters, those parameters become
    template parameters on the struct. If a method's return type involves a type
    variable that is NOT one of the inductive's parameters (i.e. it is an
    "indexed" type variable), it cannot be expressed in the C++ type system and
    must be erased to [std::any].

    For example, consider: [Inductive Foo (A : Type) := mk : A -> Foo A.]
    [Definition bar (A B : Type) (x : Foo A) : B := ...] Here [B] is not a
    parameter of [Foo], so [bar]'s return type is erased to [std::any] in the
    method signature.

    The algorithm: 1. Build a mapping from each inductive [GlobRef] to its
    parameter variable names (the [type_variables] that correspond to kept parameters).
    2. For each registered method, find its Core type in the structure, extract
    the return type, and ask [ret_is_erased] whether it has a C++ spelling. 3.
    If it does not, set [returns_any = true] in the method's entry.

    Whether a type erases is a judgement about C++ types, which this module does
    not otherwise make: it records which functions are methods, it does not type
    them.  So the judgement arrives as a parameter rather than as a call into
    {!Core_to_cpp.Lower_expr}, which would make the two modules mutually dependent. *)
let compute_returns_any
    ~(ret_is_erased : Id.t list -> Core.Type.t -> bool) tbl
    (s : Core.Program.t) =
  (* Step 1: In a single walk of the structure, build (a) IndRef -> param_vars
     for all inductives and (b) a term-ref -> Core type index so step 2 can look
     up each method's type in O(1) instead of re-walking the whole structure
     per method. *)
  let ind_param_vars : Id.t list Core.Ref.User.Tbl.t = Core.Ref.User.Tbl.create 32 in
  let method_types : Core.Type.t Core.Ref.User.Tbl.t = Core.Ref.User.Tbl.create 256 in
  let rec collect_from_sel sel =
    List.iter
      (fun (_l, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
          Array.iteri
            (fun i p ->
              let ind_ref = GlobRef.IndRef (kn, i) in
              let (param_vars, _) = Base.Table.ind_param_vars ind p in
              (* Including the promoted variables the payloads name: those are
                 parameters of the generated struct too, so they are in scope
                 in a method's return type.  See {!Base.Table.ind_promoted_params}. *)
              Core.Ref.User.Tbl.replace ind_param_vars ind_ref
                (Base.Table.ind_promoted_params kn @ param_vars) )
            ind.packets
        | Core.Module.Structure_item.Declaration ((Core.Decl.Value _ | Core.Decl.Recursive_group _) as d) ->
          List.iter
            (fun (fd : Core.Recursion.Definition.t) -> Core.Ref.User.Tbl.replace method_types fd.entity fd.type_)
            (Base.Core_util.term_defs d)
        | Core.Module.Structure_item.Module m ->
          ( match m.expr with
          | Core.Module.Expr.Structure {path = _mp; items = inner_sel} -> collect_from_sel inner_sel
          | _ -> () )
        | _ -> () )
      sel
  in
  List.iter (fun (_mp, sel) -> collect_from_sel sel) s;
  (* Step 2: For each registered method, find its Core type and check whether the
     return type is erased. *)
  RefTbl.iter
    (fun func_ref info ->
      match Core.Ref.User.Tbl.find_opt ind_param_vars info.epon_ref with
      | None -> ()
      | Some param_vars ->
        (* Extract the return type from a curried arrow type. *)
        let rec get_return_type = function
          | Core.Type.Arrow {result = t2; _} -> get_return_type t2
          | ret -> ret
        in
        (* Step 3: Look up this method's Core type (indexed in step 1) and check
           whether its return type is erased. *)
        ( match Core.Ref.User.Tbl.find_opt method_types func_ref with
        | None -> ()
        | Some ty ->
          let ret_core = get_return_type ty in
          if ret_is_erased param_vars ret_core then
            RefTbl.replace tbl func_ref {info with returns_any = true} ) )
    tbl

(** {2 Public API} *)

(** Tell the naming layer which functions [reg] emits inside their
    inductive's struct, whose C++ names must keep clear of the members that
    struct generates ({!Base.Common.reserve_methodified}). *)
let reserve_names (reg : t) =
  RefTbl.iter (fun func_ref (info : method_info) -> Base.Common.reserve_methodified ~ind:info.epon_ref func_ref) reg.methods


(** Build the complete method registry from the full extraction structure.

    This is the main entry point, called before any C++ code is rendered:
    by {!Driver.Program_facts.analyze_program}, by {!Emit.Files.prepare_structure} for the
    unit being rendered, and by [Normalize].

    The two-phase approach (register methods, then compute returns_any) is
    necessary because [compute_returns_any] needs the full set of registered
    methods and all inductives' parameter information to work correctly. *)
let create ~ret_is_erased (s : Core.Program.t) : t =
  let tbl = RefTbl.create 100 in
  let cands = Core.Ref.User.Tbl.create 32 in
  (* Gather all top-level declarations across all modules. These serve as
     [parent_decls] for the recursive scan, enabling cross-module method
     detection (e.g. a function at file scope that takes a type from a
     sub-module as its argument). *)
  let all_top_level_decls = List.concat_map snd s in
  deferred_top_level := [];
  List.iter
    (fun (_mp, sel) ->
      pre_register_methods_from_structure
        tbl
        cands
        ~at_top_level:true
        all_top_level_decls
        sel )
    s;
  (* The rule about calls for top-level siblings, now that every inductive's
     methods are registered: a callee that is a method of any type is fine. *)
  let deferred = List.rev !deferred_top_level in
  deferred_top_level := [];
  List.iter
    (fun (_, _, register) -> register ())
    (settle_file_calls
       ~already_method:(fun c -> RefTbl.mem tbl c)
       ~calls:(fun (_, callees, _) -> callees)
       ~ref_of:(fun (r, _, _) -> r)
       deferred);
  compute_returns_any ~ret_is_erased tbl s;
  {methods = tbl; candidates = cands}

(** Lookup full method information for a registered function. Returns
    [Some method_info] if the function is a method, [None] otherwise. *)
let lookup (reg : t) (func_ref : GlobRef.t) : method_info option =
  RefTbl.find_opt reg.methods func_ref

(** Check if a function reference is registered as a method. Returns
    [Some (epon_ref, this_pos)] if registered, [None] otherwise. *)
let is_registered_method (reg : t) (func_ref : GlobRef.t) :
    (GlobRef.t * int) option =
  match RefTbl.find_opt reg.methods func_ref with
  | Some info -> Some (info.epon_ref, info.this_pos)
  | None -> None

(** The method's value-parameter count, receiver included; [0] when unknown. *)
let lookup_arity (reg : t) (func_ref : GlobRef.t) : int =
  match RefTbl.find_opt reg.methods func_ref with
  | Some info -> info.arity
  | None -> 0

(** Get inductive type variable positions deducible from the method receiver.
    Returns the list of type variable indices that can be omitted from the
    method's template parameters. *)
let lookup_ind_tvar_positions (reg : t) (func_ref : GlobRef.t) : int list =
  match RefTbl.find_opt reg.methods func_ref with
  | Some info -> info.ind_tvar_positions
  | None -> []

(** Check if a method returns [std::any] due to type erasure of indexed return
    types. Returns [true] if the method's return type cannot be expressed in C++
    template parameters. *)
let method_returns_any (reg : t) (func_ref : GlobRef.t) : bool =
  match RefTbl.find_opt reg.methods func_ref with
  | Some info -> info.returns_any
  | None -> false

(** Get all method candidates for a given eponymous inductive type. Returns a
    list of (func_ref, body, type, this_position) tuples for methods belonging
    to this type. *)
let get_candidates (reg : t) (ind_ref : GlobRef.t) : method_candidate list =
  match Core.Ref.User.Tbl.find_opt reg.candidates ind_ref with
  | Some l -> l
  | None -> []

(** The candidate rendering would make of [func_ref] as a method of
    [epon_ref], which the scan in {!create} must already have registered:
    rendering reads the registry and adds nothing to it.  Under
    [CRANE_CHECK_IR] a method the scan missed is reported. *)
let planned_candidate (reg : t) (epon_ref : GlobRef.t) (func_ref : GlobRef.t)
    (body : Core.Expr.t) (ty : Core.Type.t) : method_candidate option =
  match method_receiver ~func:func_ref epon_ref body ty with
  | None -> None
  | Some (pos, _) -> (
    match RefTbl.find_opt reg.methods func_ref with
    | Some info when globref_equal info.epon_ref epon_ref -> Some (func_ref, body, ty, pos)
    | _ ->
      Base.Probe.violation "method registry"
        Pp.(
          str "rendering found " ++ GlobRef.print func_ref ++ str " a method of "
          ++ GlobRef.print epon_ref ++ str ", which the registry's scan did not" );
      None )

(** Collect [Core.Decl.Type_alias] refs from a declaration list that share [modpath],
    excluding inline-custom types (typed mappings).
    These produce [Core.Decl.Type_alias] entries but are not real C++ type aliases; including
    them would incorrectly block method candidates whose signatures reference
    the inlined name.

    Works with both [Core.Module.Signature_item.t] lists (used during pre-scan) and
    [Core.Module.Structure_item.t] lists (used during rendering) via [extract_decl]. *)
let collect_module_type_aliases ~extract_decl modpath decls =
  List.fold_left
    (fun acc item ->
      match extract_decl item with
      | Some (Core.Decl.Type_alias {entity = r; _})
        when Names.ModPath.equal (modpath_of_r r) modpath
          && not (Base.Table.is_any_inline_custom r) ->
        r :: acc
      | _ -> acc)
    [] decls
