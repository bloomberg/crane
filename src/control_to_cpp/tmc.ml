(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Tail-modulo-cons loopification for {!Loopify}: detection, the
    destination-passing rewrite, and the Perceus reuse cursor the loop uses
    under [Crane Reuse].  Rewrites {!Cpp_ir.Lowered} function bodies; which
    functions it lowers, and the shapes of the cells each turn builds, come
    from the recursion plan or the loop's ControlIR. *)

open Names
open Cpp_ir.Type
open Cpp_ir.Stmt
open Cpp_ir.Expr
open Analysis
open Tail

(** {3 Tail Modulo Cons (TMC)}

    When a non-tail recursive call appears nested inside one or more constructor
    factories (e.g., [Cons_(x, RECURSE(xs))] or
    [Cons_(x, Cons_(x, RECURSE(xs)))]), the function can be optimized using
    destination-passing style: allocate the constructor cells immediately with
    [nullptr] holes, link them together, then fill the innermost hole on the
    next iteration.  This achieves O(1) extra space instead of O(n) frame stack.

    See Bour, Clément, Scherer 2021 — "Tail Modulo Cons". *)

(** One constructor cell allocation in a (possibly nested) TMC chain.
    For [cons x (cons x (stutter xs))], the outer [cons x _] and inner
    [cons x _] are each represented by one [tmc_cell_alloc]. *)
type tmc_cell_alloc = {
  factory : expr;
      (** The constructor factory the call names, a [Type_member] of the
          inductive, e.g. [list<T>::cons] *)
  constructor : GlobRef.t;  (** The constructor the cell is built by *)
  type_ : ty;
      (** The cell's type, e.g., [list<T>], as the factory call records what
          it yields: spelled as a type, which the factory's qualifier, a
          value's spelling, is not *)
  ctor_name : string;
      (** The constructor struct's name
          ({!Base.Type_util.ctor_struct_name_of_ref}), e.g. ["Cons"] *)
  rec_field_idx : int;
      (** Index of the recursive argument (the hole) among the constructor
          args, in declared order *)
  non_rec_args : (int * expr) list;
      (** [(index, expr)] for non-recursive arguments, indexed the same way *)
  n_args : int;
      (** Total number of constructor arguments *)
  ptr_fields : ptr_field list;
      (** The fields stored as [shared_ptr] in the struct, indexed like the
          arguments and the struct's fields.  Used by {!build_cell_call} to wrap value-type args in
          [make_shared] for direct struct construction. *)
}

(** Information about a single TMC-eligible branch: a return expression of the
    form [CtorFactory(... CtorFactory(non_rec_args, RECURSE(rec_args)) ...)].
    The cell list is outermost-first, innermost-last. *)
module Branch_info = struct
  type t = {
    cells : tmc_cell_alloc list;
        (** Constructor cells, outermost first, innermost last *)
    rec_args : expr list;
        (** Arguments to the innermost recursive call *)
    call : expr;  (** The innermost recursive call *)
  }
end

(** Where a loop assembles its result, decided once per function from the
    return type and the reuse policy.  Each says what [_write] points at and
    what the function returns, so the three cannot be mixed within a loop. *)
type result_storage =
  | Value_root of ty
      (** A value-type result, assembled in a local [std::optional]: the first
          node is the result itself, so only the cells below it are
          allocated, and an empty result allocates nothing.  [_write] is null
          until that first node has been placed. *)
  | Boxed_root of ty
      (** A value-type result whose first cell is a heap cell like the rest,
          moved out at the end.  The Perceus reuse cursor needs it: it recycles
          an input cell into every output cell, the first included. *)
  | Pointer_result of ty
      (** A result that is itself the pointer at the head of the chain. *)

(** What a loop's result is, decided from the inductive it builds -- the one
    of the outermost cell of every turn building it ({!planned_result}) --
    not from how the C++ return type is spelled: [values] where its cells
    are values held behind the pointer of the field the next cell fills
    (neither coinductive nor a custom), [shared] where it is a shared
    variant, whose slot holds no cell to recycle. *)
type planned_result = {
  values : bool;
  shared : bool;
}

(** The storage a loop without the reuse cursor assembles a [planned]
    result of C++ type [ret_ty] in. *)
let storage_of (planned : planned_result) ret_ty = if planned.values then Value_root ret_ty else Pointer_result ret_ty

(* Whether a result may be assembled in cells a reuse cursor recycles: one
   of values under the reuse policy, unless a shared variant. *)
let recyclable_result u (planned : planned_result) =
  planned.values && Base.Table.reuse_here () && Unit_plan.Context.non_atomic_rc u && not planned.shared

(** The value type a cell holds behind its pointer, when cells are values. *)
let cell_value_type = function
  | Value_root t | Boxed_root t -> Some t
  | Pointer_result _ -> None

(** {3 TMC detection}

    Analyze function bodies to detect the Tail-Modulo-Cons pattern:
    non-tail recursive calls nested inside one or more constructor factories. *)

(** Test whether an expression is a constructor factory call, i.e.,
    [Type::cons(args)].  Returns [(c, factory, ty, ctor_name, args)] where
    [c] is the constructor, [factory] the callee, [ty] the type the call
    yields (e.g., [list<T>]), [ctor_name] the constructor struct name (e.g.,
    ["Cons"]), and [args] the constructor arguments.

    The qualifier of [factory] names the same type, but as a value spells
    it, to select a member function; as a type an inductive is written as
    translation recorded it, the one place that knows the inductives in
    scope: a [Fin.t] whose struct was put at file scope is [T], not
    [Fin::T].

    A factory call records the constructor it builds ({!Cpp_ir.Expr.Call.signature}),
    and the struct is named after that constructor
    ({!Base.Type_util.ctor_struct_name_of_ref}).  The factory's own name does
    not say: it is the struct's lowercased, so [PeanoSucc] and [WW] have
    factories [peanosucc] and [ww], from which no capitalisation recovers
    them. *)
let is_ctor_factory_call ~unit = function
  | Call ({constructs = Some c; yields; _}, (Type_member (qualifier, _) as factory), args) ->
    let ty = match yields with Typed t -> t | _ -> qualifier in
    let struct_name = Base.Type_util.ctor_struct_name_of_ref c in
    (* A TMC-wrapping constructor has a field behind the pointer -- the hole
       the recursion writes into -- so it has pointer fields ({!pointer_fields_of});
       one that has none is no cell. *)
    if not (Option.has_some (pointer_fields_of unit (Base.Common.ctor_owner_key c, struct_name))) then None
    else Some (c, factory, ty, struct_name, args)
  | _ -> None

(** The cell the call of [factory] on [args] builds by the constructor [c],
    of the constructor struct [ctor_name] of [cell_ty], its argument [idx]
    the hole. *)
let make_cell ~unit ~constructor ~factory ~cell_ty ~ctor_name args idx =
  let n_args = List.length args in
  let uptr_idxs =
    match pointer_fields_of unit (Base.Common.ctor_owner_key constructor, ctor_name) with
    | Some fields -> fields
    | None -> [Recursive idx]
  in
  { factory = factory;
    constructor = constructor;
    type_ = cell_ty;
    ctor_name = ctor_name;
    rec_field_idx = idx;
    non_rec_args =
      List.concat (List.mapi (fun i a -> if i <> idx then [(i, a)] else []) args);
    n_args = n_args;
    ptr_fields = uptr_idxs }

(** The constructors a branch builds around a recursive call, outermost
    first, each with the argument, in its declared order, that is its hole;
    and the occurrence the call is made of, where it is known. *)
type shape = {
  constructors : (GlobRef.t * int) list;
  call : Core.Occurrence.t option;
}

(** The shapes of the recursion plan's [chains] ({!Core_plan.Recursion.strategy}),
    which do not say which call each is around. *)
let chain_shapes chains =
  List.map
    (fun (ch : Core_plan.Recursion.chain) ->
      { constructors = List.map (fun (c : Core_plan.Recursion.cell) -> (c.constructor, c.hole)) (ch.around @ [ch.innermost]);
        call = None } )
    chains

(** The shapes of the turns [into] of a loop's ControlIR that build what
    they return, each around the call it continues by. *)
let control_shapes into =
  List.map
    (fun (c : Control_ir.Term.continue_into) ->
      { constructors = List.map (fun (cell : Control_ir.Term.cell) -> (cell.constructor, cell.hole)) (Core.Nonempty.to_list c.cells);
        call = Some c.next.occurrence } )
    into

(** The result of a loop whose turns build along [shapes]: the inductive of
    the outermost constructor of every shape, which must be one.  Under
    [CRANE_CHECK_IR] the decision is checked against the C++ return type
    [ret_ty] it was read off before ({!is_value_type_ret}), which a loop
    building no one inductive outermost, a violation, falls back to. *)
let planned_result shapes ret_ty =
  let read_off_type =
    let rec shared = function
      | Entity_application (r, _, _) -> Base.Table.is_shared_variant r
      | In_namespace (_, t) | Const t -> shared t
      | _ -> false
    in
    {values = is_value_type_ret ret_ty; shared = shared ret_ty}
  in
  let outermost sh =
    match sh.constructors with
    | (GlobRef.ConstructRef (ind, _), _) :: _ -> Some (GlobRef.IndRef ind)
    | _ -> None
  in
  match List.sort_uniq GlobRef.CanOrd.compare (List.filter_map outermost shapes) with
  | [r] ->
    let planned = {values = (not (Base.Table.is_coinductive r)) && not (Base.Table.is_custom r);
                   shared = Base.Table.is_shared_variant r} in
    if Base.Probe.checking () && planned <> read_off_type then
      Base.Probe.violation "tail modulo cons plan"
        Pp.(
          str "the result the turns of a loop tail modulo cons build, " ++ Names.GlobRef.print r
          ++ str ", is not stored as its C++ return type says" );
    planned
  | _ ->
    Base.Probe.violation "tail modulo cons plan"
      Pp.(str "the turns of a loop tail modulo cons build no one inductive outermost");
    read_off_type

(** The return expression [expr] as the branch of the first of [shapes] it
    has: the factory calls it nests, each building its cell's constructor,
    holding the next in the cell's hole, the innermost a recursive call,
    made of the shape's call where it says.  A hole is counted among the
    constructor's declared arguments. *)
let branch_along ~unit shapes check expr =
  let rec follow expr call = function
    | [] -> None
    | (constructor, hole) :: inner -> (
      let expr = match expr with Move e -> e | e -> e in
      match is_ctor_factory_call ~unit expr with
      | Some (c, factory, cell_ty, ctor_name, args) when Base.Common.globref_equal c constructor ->
        let held = if hole < 0 then None else List.nth_opt args hole in
        let this = make_cell ~unit ~constructor:c ~factory ~cell_ty ~ctor_name args hole in
        Option.bind held (fun held ->
            match inner with
            | [] ->
              let made_of_call =
                match (call, Analysis.made_of held) with
                | None, _ -> true
                | Some o, Some o' -> Core.Occurrence.equal o o'
                | Some _, None -> false
              in
              if made_of_call then
                Option.map (fun cs -> {Branch_info.cells = [this]; rec_args = cs.args; call = held}) (check held)
              else None
            | _ ->
              Option.map (fun (br : Branch_info.t) -> {br with cells = this :: br.cells}) (follow held call inner) )
      | Some _ | None -> None )
  in
  List.find_map (fun sh -> follow expr sh.call sh.constructors) shapes
(** {3 TMC transformation}

    Converts non-tail recursive functions where the recursive call is wrapped
    in one or more constructors (e.g., [cons x (f xs)] or
    [cons x (cons x (f xs))]) into iterative loops that build the result
    top-down using destination-passing style.

    Instead of an O(n) frame stack, TMC uses O(1) extra space by allocating
    constructor cells immediately with [nullptr] holes, linking nested cells
    together, then filling the innermost hole on the next iteration.

    [_write] points at the hole the next value fills: [_head] at first,
    then the recursive field of the innermost cell built last.

    Single-cell example ([cons x (f xs)]):
    {[
      auto _cell = list::cons(x, nullptr);
      *_write = _cell;
      _write = &<_cell's recursive field>;
    ]}

    Nested-cell example ([cons x (cons x (f xs))]):
    {[
      auto _cell  = list::cons(x, nullptr);   // outer
      auto _cell1 = list::cons(x, nullptr);   // inner
      <_cell's recursive field> = _cell1;     // link
      *_write = _cell;
      _write = &<_cell1's recursive field>;   // advance to innermost
    ]} *)

(* [std::get<typename Type::Ctor>(ptr->v_mut()).<field> = val] -- the
    statement that patches the recursive field of a TMC cell.

    The field index is the hole's argument index [rec_field_idx].  The
    actual field name is
    resolved via {!Base.Common.lookup_ctor_field_name}, which returns the
    descriptive Rocq binder name (e.g. [d_tl]) when one was registered
    during inductive definition, or falls back to the positional name
    ({!Base.Common.field_param_name}: [a{idx}], or [d_a{idx}] under BDE).

    {!cell_rec_field} returns that lvalue split as [(object, field)], because
    the write-pointer update needs to take its address rather than assign to
    it; {!patch_cell_field} is the assignment. *)
(** The constructor struct [cell] is built as: [Type::Ctor]. *)
let cell_struct cell : ty = Member (cell.type_, Id.of_string cell.ctor_name)

(** The recursive field of [cell], reached from [ptr] through [access], as
    [(object, field)]. *)
let cell_rec_field ?(access : Cpp_ir.Expr.Access.t = Arrow) cell ptr =
  let field_idx = cell.rec_field_idx in
  let v_mut = Access_call (access, ptr, id_v_mut, []) in
  ( Variant_get (cell_struct cell, Some v_mut),
    Base.Common.lookup_ctor_field_name ~owner:cell.constructor cell.ctor_name field_idx )

(** [ptr]'s recursive field, as {!cell_rec_field} reaches it, assigned
    [val_expr]. *)
let patch_cell_field cell ptr val_expr =
  let obj, field_id = cell_rec_field cell ptr in
  Assign (Member (obj, field_id), val_expr)

(** A heap allocation of a [ty] built from [v]. *)
let alloc_value ty v =
  Call
    ( signature ~yields:(Shared_pointer ty) ~nargs:1 (),
      Allocate (Heap, ty),
      [v] )

(** [v] written where [storage] says the next value goes, as an expression
    that denotes the node it now is: the root, while nothing has been placed,
    and otherwise a fresh cell in the hole [_write] points at.

    That is: if [_write] is null, [_root.emplace(v)]; otherwise assign a
    fresh [std::make_shared<T>(v)] through [_write] and dereference what was
    assigned.

    [v] is spliced into both arms, of which one runs: callers pass a local. *)
let place_value ty v =
  Conditional
    ( Local id_write,
      Dereference (Binary (Assign, Dereference (Local id_write), alloc_value ty v)),
      Access_call (Dot, Local id_root, id_emplace, [v]) )

(** Write the base value [e] where the result is being assembled. *)
let place_base storage e =
  match storage with
  | Value_root ty ->
    [ Cpp_ir.Typed.bind_deduced id_value (e);
      Expression (place_value ty (Move (Local id_value))) ]
  | Boxed_root ty ->
    [Expression (Binary (Assign, Dereference (Local id_write), alloc_value ty e))]
  | Pointer_result _ ->
    [Expression (Binary (Assign, Dereference (Local id_write), e))]

(** Build a constructor call with [nullptr] at the recursive argument position.

    When [~vt_ret] is [Some ret_ty], the factory method cannot accept [nullptr]
    because the recursive parameter is a value type.  Instead we construct the
    inner struct directly and heap-allocate it:
    [std::make_shared<list<T>>(typename list<T>::Cons\{x, nullptr\})]
    (the pointer flavour's factory, [make_shared] or [crane::make_rc]).

    @param token [Some e] routes the allocation through
      [crane::make_rc_reusing_unchecked], recycling the cell [e] denotes
      instead of allocating (see {!section:reuse-cursor}).  [None] allocates.
    @param rec_arg what the recursive argument is built with, [nullptr] by
      default: the already-built inner chain, for the first cell of a
      {!Value_root} result
    @param allocate [false] builds the struct value only, unallocated (value
      returns only)
    @param cell A single TMC cell allocation descriptor
    @param vt_ret [Some ret_ty] for value-type returns, [None] otherwise *)
let build_cell_call ~unit ?token ?(rec_arg = Literal Null_pointer) ?(allocate = true) ~vt_ret cell =
  (* The cell being built is not always of the function's return type: a
     constructor may nest one of a DIFFERENT inductive ([rnode (cons r nil)]
     wraps the recursive [rose] in a [list rose]).  Allocate at the cell's own
     type, which [type_] carries. *)
  let mk_shared_cell = Allocate (Heap, cell.type_) in
  (* What that allocation yields, recorded at the one place that knows it. *)
  let shared_cell_sig =
    signature ~yields:(Shared_pointer cell.type_) ~nargs:1 ()
  in
  let expr_builds_cell_type e =
    match is_ctor_factory_call ~unit e with
    | Some (_, _, ty, _, _) -> ty = cell.type_
    | None -> false
  in
  let args =
    List.init cell.n_args (fun i ->
      if i = cell.rec_field_idx then rec_arg
      else
        match List.assoc_opt i cell.non_rec_args with
        | Some e when vt_ret <> None -> (
          match List.find_opt (fun f -> ptr_field_index f = i) cell.ptr_fields with
          | Some (Boxed _) ->
            (* A boxed field holds some other inductive: allocate at the
               argument's own type, as the call building it records it, or
               else at the type the field is declared to hold, which alone
               says whether it is a pointer's cell or a shared variant's
               slot ({!Core_plan.Pointer_slot}). *)
            let boxed =
              match Cpp_ir.Typed.carried e with
              | Some (Typed t)
                when not
                       (Cpp_ir.Children.exists_type
                          (function Auto | Any | Obligation _ | Decltype_auto | Type_of _ -> true | _ -> false)
                          t ) ->
                t
              | _ -> (
                let rec type_arguments : ty -> ty list = function
                  | In_namespace (_, t) | Const t -> type_arguments t
                  | Entity_application (_, l, _) -> l
                  | _ -> []
                in
                match
                  Core_plan.Pointer_fields.pointee unit.Unit_plan.Context.pointer_fields
                    (Base.Common.ctor_owner_key cell.constructor, cell.ctor_name)
                    ~type_arguments:(type_arguments cell.type_) i
                with
                | Some t -> t
                | None -> Decay (Type_of e) )
            in
            Call
              ( signature ~yields:(Shared_pointer boxed) ~nargs:1 (),
                Allocate (Heap, boxed),
                [e] )
          | Some (Recursive _) ->
            Call (shared_cell_sig, mk_shared_cell, [e])
          | None when expr_builds_cell_type e ->
            Call (shared_cell_sig, mk_shared_cell, [e])
          | None -> e )
        | Some e -> e
        | None ->
          converting_ctor Any [] )
  in
  match vt_ret with
  | Some _ ->
    (* Direct struct construction, heap-allocated:
       make_shared<Type>(typename Type::Ctor{args...}) *)
    let struct_init =
      Type_name (cell_struct cell)
    in
    let cell_expr = Call (call_opaque, struct_init, args) in
    if not allocate then cell_expr
    else (match token with
     | Some tok ->
       (* T is deduced from the token's [rc<T>]; the cell value is built from
          the constructor struct exactly as [make_rc] would build it. *)
       Call (call_opaque, Runtime Cpp_ir.Crane_rt.Make_rc_reusing_unchecked,
                    [tok; cell_expr])
     | None -> Call (shared_cell_sig, mk_shared_cell, [cell_expr]))
  | None ->
    Call (call_opaque, cell.factory, args)

(** Borrowing fix-up for the TMC loop: the scrutinee is reached through a
    pointer shadow.  See the ownership discussion in {!transform_tmc} -- under
    the reuse cursor the scrutinee is owned but not known to be unique, and only
    [crane::reuse_step] may consume it. *)
let borrow_cursor_matches shadow_params stmts =
  Cpp_passes.Simplify.borrow_matches_on
    (List.filter_map
       (fun (s : Shadow.t) -> if borrowed_pointer_shadow s then Some s.name else None)
       shadow_params)
    stmts

(** Drop [std::move] from every read of a loop-invariant parameter.

    An invariant parameter lives in function scope and is read by every
    iteration of the loop, but the recursion it came from gave each activation
    its own copy.  The ownership plan ({!Ownership_ir.Region}) sees only the source
    program's single syntactic occurrence, so it happily marks e.g. the base
    case of [repeat_with_sep] as [_result = std::move(s)] -- and the resume
    handler then reads [s] again on the next turn of the loop.  The last
    syntactic use is not the last dynamic use once the body is a loop.

    A type whose move is a copy hides this: the stale read still sees a live
    value.  With a cheap move the same code reads a moved-from value and
    crashes, so this is fixed for the loop shape itself, not for one
    special-member policy.

    Dropping a move only ever copies where it could have moved, so the pass
    cannot change meaning.  [block] maps the statement rewrite over a block:
    over every statement, or only over a block that goes round the loop
    again. *)
let unmove_in invariant_params ~block stmts =
  let rec expr = function
    | Move (Local id) when Id.Set.mem id invariant_params -> Local id
    | Lambda l when List.exists (fun x -> Id.Set.mem x invariant_params) l.moved ->
      expr
        (Lambda {l with moved = List.filter (fun x -> not (Id.Set.mem x invariant_params)) l.moved})
    | e -> map_expr ~fl:(block stmt) expr stmt Fun.id e
  and stmt s = map_stmt ~fl:(block stmt) expr stmt Fun.id s in
  if Id.Set.is_empty invariant_params then stmts else block stmt stmts

(** {!unmove_in} over every statement of [stmts], wherever they lead. *)
let unmove_invariant_params invariant_params stmts =
  unmove_in invariant_params ~block:List.map stmts

(** Drop the moves of a loop-invariant parameter from every path that goes
    round the loop again: a read the source program's single activation
    takes last -- a closure capturing it after the recursive call, in a tail
    modulo cons -- is read again by the next iteration.  A path that leaves
    the loop, by [break] or [return], is its last reader, and keeps its moves. *)
let unmove_invariant_on_continue invariant_params stmts =
  let rec mentions_continue l =
    List.exists
      (fun s ->
        s = Continue
        || fold_stmt_children ~on_expr:(fun acc _ -> acc)
             ~on_stmts:(fun acc l -> acc || mentions_continue l)
             false s )
      l
  in
  let leaves l =
    (match List.rev l with (Break | Return _ | Throw _) :: _ -> true | _ -> false)
    && not (mentions_continue l)
  in
  unmove_in invariant_params
    ~block:(fun stmt l -> if leaves l then l else List.map stmt l)
    stmts

(** [stmts], the loop's body, with every [break] that would leave only a
    [switch] replaced by [return ret], what follows the loop.  A base case
    leaves the loop by [break], and inside an enum's match, a [switch], that
    leaves the switch alone: the loop then goes round again on the same
    input, for ever.  An inner loop's [break] is its own, and a lambda's
    body is not this loop's. *)
let return_from_switches ret stmts =
  let rec block ~in_switch l = List.map (stmt ~in_switch) l
  and stmt ~in_switch = function
    | Break when in_switch -> Return (Some ret)
    | Switch {scrutinee = scrut; enum = r; branches = branches; default = default} ->
      Switch {scrutinee = scrut;
              enum = r;
              branches = List.map (fun (p, b) -> (p, block ~in_switch:true b)) branches;
              default = Option.map (block ~in_switch:true) default}
    | (While _ | For_range _) as s -> s
    | s -> map_stmt Fun.id (stmt ~in_switch) Fun.id s
  in
  block ~in_switch:false stmts

(** The cursor declined where its lowering cannot carry out the step its plan
    takes ({!cursor_step}): the loop is built without it. *)
exception Cursor_declined

(** The cells [cells] and the arguments [args] of a turn with what the
    cursor's [step] reads first bound to temporaries, and the declarations
    of those temporaries: the arguments of its cells the step names, and the
    next values of the parameters it names ({!Reuse_cursor.step}), each at
    its position among [params], whose shadows, where they vary, are
    [shadow_params].  [reuse_step] moves the field out of a unique cell, and
    the cell is then rebuilt in its own storage, or released: a read of
    either evaluated after them sees a null handle, the rebuilt cell, or
    freed storage.  A pointer shadow's next value would point into the
    temporary, and the cursor is declined.  Each temporary is read once,
    where the read it holds was, and moved there. *)
let read_before_step (step : Reuse_cursor.step) varying shadow_params cells args =
  let decls = ref [] in
  let bind e =
    let n = List.length !decls in
    let id = Id.of_string (if n = 0 then "_read" else "_read" ^ string_of_int n) in
    decls := Cpp_ir.Typed.bind_deduced id (e) :: !decls;
    Move (Local id)
  in
  let cells_read_first = match step.action with Recycle {cells_read_first} -> cells_read_first | Release -> [] in
  let cells =
    List.mapi
      (fun k cell ->
        { cell with
          non_rec_args =
            (* The last declared first, the order their temporaries are
               numbered and declared in. *)
            List.rev_map
              (fun (i, e) -> if List.mem (k, i) cells_read_first then (i, bind e) else (i, e))
              (List.rev cell.non_rec_args) } )
      cells
  in
  let shadows = ref shadow_params in
  let rec_args =
    List.mapi
      (fun i (is_varying, e) ->
        let shadow =
          if not is_varying then None
          else
            match !shadows with
            | s :: rest ->
              shadows := rest;
              Some s
            | [] -> None
        in
        if not (List.mem i step.arguments_read_first) then e
        else
          match shadow with
          | Some s when borrowed_pointer_shadow s -> raise Cursor_declined
          | Some _ -> bind e
          | None -> e )
      (List.combine varying args)
  in
  (List.rev !decls, cells, rec_args)

(** {2:reuse-cursor Perceus reuse cursor}

    A TMC loop walks its input by borrowed pointer and allocates a fresh output
    cell per iteration.  When the input spine is owned and unshared, that is one
    allocation and one free per element for cells that are structurally the same
    shape -- the input cell is dead the moment its output counterpart is built.
    Recycling it directly is Perceus/FBIP reuse, and turns a linear traversal
    into a zero-allocation one.

    Two things are needed that the borrowed walk does not have.  First, an
    owning handle: a raw pointer cannot hand a cell to be recycled, so the loop
    carries [_own], the [rc] on the cell the cursor stands on ([_own] is null on
    the first iteration, where the cursor is on the by-value root -- not a heap
    cell, hence nothing to recycle).  Second, a uniqueness test, since a shared
    cell must not be touched; [_uniq] carries it, and latches false permanently
    on the first shared cell, because a cell reachable from another holder makes
    every deeper cell reachable too.

    Both live in [crane::reuse_step] (rc.h), which returns the recycling token
    and an owning handle on the recursive field -- taken before the cell is
    recycled out from under it.  The emitted body is therefore straight-line
    with no reuse branch of its own:

    {[
      const auto& [a0, a1] = std::get<Cons>(cur_l->v());
      auto _rs   = crane::reuse_step(_own, _uniq, a1);
      auto _cell = crane::make_rc_reusing_unchecked(std::move(_rs.token),
                                                    lst::Cons(f(a0), nullptr));
      *_write = std::move(_cell);
      _write  = &std::get<Cons>(_cell->v_mut()).a1;   // via the new cell
      _own    = std::move(_rs.next);
      cur_l = _own.get();
    ]}

    A turn that walks on building nothing steps alike, and drops the token:
    the cell it leaves is released, or, shared, left to its other holders.

    Which parameter is the cursor, at which turns it steps, and what each
    step reads first are the loop's {!Reuse_cursor} plan, decided over its
    ControlIR: every turn passes the cursor itself or a field of the cell it
    stands on, so [_own] always owns that cell; a turn walking on rebuilds
    one cell of the cursor's type or none; and nothing the turn reads of the
    cell is read after the steal, the rebuilding or the release
    ({!read_before_step}).  Here the step is only carried out: the field is
    what the recursive call's argument dereferences, directly or through a
    reference [derefs] binds to the dereference
    ({!Tail.make_shadow_updates}), and a temporary can hold a cell's
    argument or a value shadow's next value, but not another pointer
    shadow's, which would then point into the temporary -- such a walk
    declines the cursor. *)
let cursor_step ~(cursor : Reuse_cursor.t) ~derefs varying shadow_params call args =
  match Option.map (Reuse_cursor.step_at cursor) (Analysis.made_of call) with
  (* A turn of unknown origin may be one the cursor walks on at. *)
  | None -> raise Cursor_declined
  | Some None -> None
  | Some (Some step) ->
    let shadow =
      List.nth_opt shadow_params
        (List.length (List.filter Fun.id (List.filteri (fun i _ -> i < cursor.parameter) varying)))
    in
    if List.compare_lengths varying args <> 0 then raise Cursor_declined;
    (* The field dereferenced, or named through a reference bound to its
       dereference. *)
    let field = function
      | Some (Dereference field) -> Some field
      | Some (Local v) -> List.find_map (fun (x, pointer) -> if Id.equal v x then Some pointer else None) derefs
      | Some _ | None -> None
    in
    match (List.nth_opt varying cursor.parameter, shadow, field (List.nth_opt args cursor.parameter)) with
    | Some true, Some s, Some field when borrowed_pointer_shadow s -> Some (step, s.Shadow.name, field)
    | _ ->
      Base.Probe.violation "reuse cursor"
        Pp.(str "a turn the cursor steps at does not walk a pointer shadow on to a field of its cell");
      raise Cursor_declined

(** The statements stepping the cursor on to [field]: the reads [reads]
    first, then [reuse_step], which takes the token and the field. *)
let step_stmts reads field =
  reads
  @ [ Cpp_ir.Typed.bind_deduced id_rstep (Call (call_opaque, Runtime Cpp_ir.Crane_rt.Reuse_step, [Local id_own; Local id_uniq; field]) ) ]

(** The shadow updates [updates] of a turn the cursor steps at, its own
    shadow [cursor_id] advanced through [_own] instead: the field has been
    stolen into [_rs.next] (the cell it lived in may since have been
    recycled or released), and [_own] is what keeps the next cell alive now
    that the current one is gone. *)
let advance_cursor cursor_id updates =
  let is_cursor_update = function
    | Bind_variable (id, Existing, _) | Expression (Binary (Assign, Local id, _)) -> Id.equal id cursor_id
    | _ -> false
  in
  List.filter (fun s -> not (is_cursor_update s)) updates
  @ [ Expression (Binary (Assign, Local id_own, Move (Access (Dot, Local id_rstep, Id.of_string "next"))));
      Expression (Binary (Assign, Local cursor_id, Access_call (Dot, Local id_own, id_get, []))) ]

(** The jump the tail call [call] passing [args] becomes, its shadow
    updates [updates args]: where the cursor walks on there, the turn builds
    nothing and releases the cell it leaves. *)
let cursor_jump ?cursor ~cursor_used ~derefs ~updates varying shadow_params call args =
  match Option.bind cursor (fun cursor -> cursor_step ~cursor ~derefs varying shadow_params call args) with
  | None -> updates args
  | Some (({action = Release; _} as step), cursor_id, field) ->
    cursor_used := true;
    let reads, _, args = read_before_step step varying shadow_params [] args in
    step_stmts reads field @ advance_cursor cursor_id (updates args)
  | Some ({action = Recycle _; _}, _, _) ->
    Base.Probe.violation "reuse cursor" Pp.(str "a turn building nothing would recycle the cell it leaves");
    raise Cursor_declined

(** Generate statements for a TMC branch with possibly nested constructor cells.
    Allocates all cells with [nullptr] holes, links consecutive pairs via
    {!patch_cell_field}, writes the outermost cell through [_write], and
    points [_write] at the innermost cell's hole.  Under {!Value_root} the
    outermost cell is built as a value instead and placed with
    {!place_value}.

    For a single cell, emits the single-cell form of the TMC transformation
    above.  For nested cells (e.g., [cons x (cons x (RECURSE xs))]), emits:
    {[
      auto _cell  = list::cons(x, nullptr);   // outer
      auto _cell1 = list::cons(x, nullptr);   // inner
      <_cell's recursive field> = _cell1;     // link
      *_write = _cell;                        // destination
      _write = &<_cell1's recursive field>;   // advance
      <shadow updates>
    ]} *)
let build_tmc_branch_stmts ~unit ?(cursor_used = ref false) ?cursor ?(derefs = []) ~storage (br : Branch_info.t)
    varying shadow_params =
  let vt_ret = cell_value_type storage in
  (* 0. Perceus reuse cursor.  See {!section:reuse-cursor}: when the loop walks
        an owned spine by pointer, the cell it is standing on is dead as soon as
        the iteration's output cell is built, so it can be recycled into that
        output instead of being freed and a fresh one allocated. *)
  let stepped =
    Option.bind cursor (fun cursor -> cursor_step ~cursor ~derefs varying shadow_params br.call br.rec_args)
  in
  let cursor, step_decl, br =
    match stepped with
    | Some (({action = Recycle _; _} as step), cursor_id, field) ->
      cursor_used := true;
      let reads, cells, rec_args = read_before_step step varying shadow_params br.cells br.rec_args in
      (Some cursor_id, step_stmts reads field, {br with cells = cells; rec_args = rec_args})
    | Some ({action = Release; _}, _, _) ->
      Base.Probe.violation "reuse cursor" Pp.(str "a turn building cells would release the cell it leaves");
      raise Cursor_declined
    | None -> (None, [], br)
  in
  let token = Option.map (fun _ -> Move (Access (Dot, Local id_rstep, Id.of_string "token"))) cursor in
  (* Generate unique cell names: _cell, _cell1, _cell2, ... *)
  let cell_names =
    List.mapi
      (fun i _ ->
        Id.of_string (if i = 0 then "_cell" else "_cell" ^ string_of_int i))
      br.cells
  in
  (* Link consecutive cells: outer.rec_field = inner.  For value-type returns
     the inner cell is moved into the outer, so the links are made
     innermost-first, or an outer link would read a moved-from pointer. *)
  let rec link_cells cells names =
    match cells, names with
    | cell :: rest_cells, outer_name :: (inner_name :: _ as rest_names) ->
      patch_cell_field cell
        (Local outer_name)
        (match vt_ret with
         | Some _ -> Move (Local inner_name)
         | None -> Local inner_name)
      :: link_cells rest_cells rest_names
    | _ -> []
  in
  (* The recursive field of the innermost cell, reached from [ptr] -- the
     outermost cell, read through [access] -- down the chain's recursive
     fields, which are pointers. *)
  let rec innermost_hole access ptr = function
    | [] -> assert false
    | [cell] ->
      let obj, field_id = cell_rec_field ~access cell ptr in
      Member (obj, field_id)
    | cell :: rest ->
      let obj, field_id = cell_rec_field ~access cell ptr in
      innermost_hole Arrow (Member (obj, field_id)) rest
  in
  let advance_to hole =
    Expression (Binary (Assign, Local id_write, Unary (Address_of, hole)))
  in
  let placement =
    match storage with
    | Value_root ty ->
      (* The cells below the first are allocated and linked as ever; the first
         is built as a value with the chain already in its recursive field, and
         becomes the root or fills the hole. *)
      let inner_cells = List.tl br.cells and inner_names = List.tl cell_names in
      let inner_decls =
        List.map
          (fun (cell_id, cell) ->
            Cpp_ir.Typed.bind_deduced cell_id (build_cell_call ~unit ~vt_ret cell))
          (List.combine inner_names inner_cells)
      in
      let inner_links = List.rev (link_cells inner_cells inner_names) in
      let rec_arg =
        match inner_names with
        | n :: _ -> Move (Local n)
        | [] -> Literal Null_pointer
      in
      let outer = List.hd br.cells in
      inner_decls @ inner_links
      @ [ Cpp_ir.Typed.bind_deduced (List.hd cell_names)
            (build_cell_call ~unit ~rec_arg ~allocate:false ~vt_ret outer);
          Bind_variable
            ( id_node,
              Declare (Reference (Lvalue, ty), None),
              place_value ty (Move (Local (List.hd cell_names))) );
          advance_to (innermost_hole Dot (Local id_node) br.cells) ]
    | Boxed_root _ | Pointer_result _ ->
      (* Only the outermost cell may take the token: one input cell dies per
         iteration, so a nested chain still recycles exactly one of its cells. *)
      let cell_decls =
        List.mapi
          (fun i (cell_id, cell) ->
            let token = if i = 0 then token else None in
            Cpp_ir.Typed.bind_deduced cell_id (build_cell_call ~unit ?token ~vt_ret cell))
          (List.combine cell_names br.cells)
      in
      let link_stmts = List.rev (link_cells br.cells cell_names) in
      let outermost = Local (List.hd cell_names) in
      let patch =
        Expression
          (Binary
             ( Assign,
               Dereference (Local id_write),
               match storage with
               | Boxed_root _ -> Move outermost
               | _ -> outermost ))
      in
      let hole =
        match storage with
        | Boxed_root _ ->
          (* The chain is held inside the cells, so walk down from [*_write]
             through each outer cell's recursive field. *)
          innermost_hole Arrow (Dereference (Local id_write)) br.cells
        | _ ->
          innermost_hole Arrow
            (Local (List.rev cell_names |> List.hd))
            [List.rev br.cells |> List.hd]
      in
      cell_decls @ link_stmts @ [patch; advance_to hole]
  in
  let shadow_updates =
    make_shadow_updates ~derefs shadow_params (filter_by_mask varying br.rec_args)
  in
  let shadow_updates =
    match cursor with None -> shadow_updates | Some cursor_id -> advance_cursor cursor_id shadow_updates in
  step_decl @ placement @ shadow_updates

(** Rewrite a single statement for TMC loopification.

    Constructs a TMC {!top_rewrite_config} and delegates to
    {!generic_rewrite_stmt}.  Base returns write the value where the result
    is assembled ({!place_base}) and break; TMC branches allocate cells with
    holes; both TMC branches and tail calls end in [Continue].

    @param storage where the result is assembled
    @param branch  a returned expression as a TMC branch ({!branch_along})
    @param check   Call checker for identifying recursive calls *)
let rewrite_tmc_visit_stmt ~unit ?(cursor_used = ref false) ?cursor ~jumped ~storage ~branch check
    varying shadow_params =
  (* Emit code for a non-tail return in the TMC context.
     [suffix] is appended after TMC branches: [[Continue]], the one
     suffix the rewrite passes. *)
  let tmc_on_other_return ~derefs ~suffix e =
    let n = count_calls_expr check e in
    if n = 0 then
      (* Base case — patch destination and stop *)
      place_base storage e @ [Break]
    else
      (* TMC branch — allocate cell(s) with holes, patch, continue *)
      match branch e with
      | Some br ->
        jumped br.Branch_info.call;
        build_tmc_branch_stmts ~unit ~cursor_used ?cursor ~derefs ~storage br varying shadow_params
        @ suffix
      | None ->
        (* A call the plan's chains do not reach stays a call; the loop is
           then not taken ([Loopify.apply_nontail_loopification]). *)
        [Return (Some e)]
  in
  let inner_rc =
    { Tail.Loop_rewrite_config.check = check;
      varying = varying;
      shadow_params = shadow_params;
      jumped = jumped;
      last_reads = (fun _ _ -> []) }
  in
  generic_rewrite_stmt
    { inner = inner_rc;
      jump =
        (fun ~derefs ~updates call args ->
          cursor_jump ?cursor ~cursor_used ~derefs ~updates varying shadow_params call args @ [Continue]);
      on_other =
        (fun ~derefs e -> wrap_as_block (tmc_on_other_return ~derefs ~suffix:[Continue] e));
      rewrite_branch = Fun.id;
      detect_void_tail = false }

(** Transform a TMC-eligible function body into a [while] loop with
    destination-passing style.

    @param param_inits Optional custom initializers for shadow variables
    @param jumped told each recursive call rewritten: a tail call into a jump,
                  and the call a branch's cells are built around
    @param varying which parameters the loop varies, one flag per parameter
    @param parts which parameters every recursive call passes a part of what
                 it was passed ({!Tail.pointer_safe_flags})
    @param shapes the branches' shapes ({!branch_along})
    @param cursor the loop's {!Reuse_cursor}, its parameters positioned
                  among [params], where it has one
    @param tparams the function's template parameters
    @param check Call checker for identifying recursive calls
    @param params Function parameters
    @param modes How each of [params] is passed, parallel to it
    @param ret_ty Return type
    @param body Function body
    @return Transformed body with TMC while loop *)
let transform_tmc ?(param_inits = []) ?(jumped = ignore) ?cursor ~unit ~varying ~parts ~modes ~shapes tparams
  check params ret_ty body =
  let branch = branch_along ~unit shapes check in
  let planned = planned_result shapes ret_ty in
  let { Tail.Shadow_setup.varying = varying; varying_params = varying_params; varying_modes;
        shadow_params = shadow_params; subs = subs } =
    build_shadow_setup ~unit ~varying ~parts ~modes ~sites:(recursive_arguments check body) tparams params body
  in
  (* Shadow variable declarations.
     For pointer params with custom inits (e.g., _self = this in methods), only
     strip references but keep const — const T* must stay const to match this.
     For other params (typically const shared_ptr<T>&), strip both ref and const
     so the shadow variable becomes a mutable shared_ptr<T>. *)
  let shadow_decls =
    List.map2
      (fun ((orig_id, ty), mode) (shadow : Shadow.t) ->
        let has_custom_init = List.mem_assoc orig_id param_inits in
        let init_expr =
          match List.assoc_opt orig_id param_inits with
          | Some custom -> custom
          | None -> tail_shadow_init orig_id shadow mode ty
        in
        (* Declare the shadow at the shadow's type, not the parameter's: where
           {!tail_shadow_type} chose something else, it chose it because the
           parameter's own type cannot hold what the loop will put here.  A
           pointer shadow is a pointer to const. *)
        let decl_ty = match shadow.hold with
          | Through_pointer | Receiver | In_place -> shadow.ty
          | Value ->
            if has_custom_init then strip_ref_type shadow.ty
            else strip_ref_and_const_type shadow.ty
        in
        Cpp_ir.Typed.bind (shadow.name) (decl_ty) (init_expr) )
      (List.combine varying_params varying_modes)
      shadow_params
  in
  (* Substitute param references in body *)
  let body' = List.map (subst_stmt subs) body in
  (* The cursor recycles the input's cells into the result's: it needs a
     result assembled in heap cells, and an input the loop owns, which its
     first step steals the field of before any cell was proven unique -- a
     parameter the head declares by value, not a reference or a receiver. *)
  let cursor =
    match cursor with
    | Some (c : Reuse_cursor.t) when recyclable_result unit planned -> (
      match List.nth_opt modes c.parameter with
      | Some mode when Cpp_ir.Param_mode.holds_own_value mode -> Some c
      | Some _ | None -> None )
    | Some _ | None -> None
  in
  (* Rewrite body for TMC, then flatten unnecessary Block wrappers.  A step
     the cursor's lowering cannot carry out declines it, and the body is
     rewritten without it, in the storage its type has: the first cell is
     allocated on the heap only for the cursor to recycle into.  The calls
     taken are told once, of the rewrite kept. *)
  let rewrite storage cursor =
    let cursor_used = ref false and jumps = ref [] in
    let jumped e = jumps := e :: !jumps in
    let body =
      List.map
        (rewrite_tmc_visit_stmt ~unit ~cursor_used ?cursor ~jumped ~storage ~branch check varying shadow_params)
        body'
    in
    (body, !cursor_used, List.rev !jumps)
  in
  let without_cursor () = (storage_of planned ret_ty, rewrite (storage_of planned ret_ty) None) in
  let storage, (body'', cursor_used, jumps) =
    match cursor with
    | None -> without_cursor ()
    | Some _ -> (
      match rewrite (Boxed_root ret_ty) cursor with
      | (_, true, _) as rewritten -> (Boxed_root ret_ty, rewritten)
      | _ | (exception Cursor_declined) -> without_cursor () )
  in
  (* Where the result is assembled, and the hole [_write] starts at. *)
  let head_ty = match storage with
    | Value_root t | Boxed_root t -> Shared_pointer t
    | Pointer_result t -> t
  in
  let root_decls =
    match storage with
    | Value_root t ->
      [ Declare_value_initialized (id_root, External (Unit_plan.Cpp_state.std_namespace () ^ "::optional", [t]));
        Bind_variable (id_write, Declare (Pointer head_ty, None), Literal Null_pointer) ]
    | Boxed_root _ | Pointer_result _ ->
      [ Declare_value_initialized (id_head, head_ty);
        Bind_variable (id_write, Declare (Pointer head_ty, None), Unary (Address_of, Local id_head)) ]
  in
  List.iter jumped jumps;
  let body'' = body'' |> strip_unnecessary_blocks |> rewrite_borrowed_shadow_uses shadow_params in
  (* The matches the loop reads through its pointer shadows.  The ownership
     plan may have passed a scrutinee owned so that a loop would have cells to
     recycle, which also made translation emit a destructive match ([auto&]
     over [v_mut()], fields moved out).  That is exactly what must not happen
     here: a shadow is a [const] pointer to a cell the loop does not own --
     under the reuse cursor, whether the cell may be consumed is not known
     until [reuse_step] tests it, and on a shared spine moving its fields out
     would corrupt the other holder; without the cursor (a walk the cursor
     declined, [combine]'s second list) nothing may consume it at all.  So the
     matches revert to borrowing, and [reuse_step] does the one steal that is
     licensed -- the recursive field of a cell it has just proven unique. *)
  let body'' = borrow_cursor_matches shadow_params body'' in
  let cursor_decls =
    if not cursor_used then []
    else
      [ Cpp_ir.Typed.bind (id_own) (head_ty) (converting_ctor head_ty []);
        (* [Named] is the *user-defined* type constructor, so the printer
           namespace-qualifies it ("Mod::bool").  This is the builtin, which
           must never be qualified. *)
        Bind_variable
          ( id_uniq,
            Declare (External ("bool", []), None),
            Literal (Bool true) )
      ]
  in
  let ret_expr = match storage with
    | Value_root _ -> Move (Dereference (Local id_root))
    | Boxed_root _ -> Move (Dereference (Local id_head))
    | Pointer_result _ -> Local id_head
  in
  let shadow_decls, body'' = drop_unread_shadows shadow_decls body'' in
  let body'' = strip_unnecessary_blocks body'' in
  let invariant_params =
    Id.Set.of_list (List.filteri (fun i _ -> not (List.nth varying i)) (List.map fst params))
  in
  let body'' = unmove_invariant_on_continue invariant_params body'' in
  let body'' = return_from_switches ret_expr body'' in
  (* A loop that builds its result front to back through a pointer into the
     last cell is what a reader of the C++ cannot tell from its types. *)
  let comment =
    Comment
      ( "Builds the result front to back: _write points at the empty tail the next cell fills."
      ^ if cursor_used then " The input's cells are reused in place while uniquely owned." else "" )
  in
  (comment :: root_decls)
  @ cursor_decls
  @ shadow_decls
  @ [
      While (Literal (Bool true), body'');
      Return (Some ret_expr);
    ]
