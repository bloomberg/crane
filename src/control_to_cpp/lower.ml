(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names
open Cpp_ir.Type
open Cpp_ir.Stmt
open Cpp_ir.Expr

type ty = Analysis.ty
type stmt = Analysis.stmt
type decl = Analysis.decl
type lambda = Analysis.lambda
type meth = Analysis.meth
type func = Analysis.func

(* How a loop is lowered: a tail loop, one built tail modulo cons, or a
   machine with a stack of frames. *)
type lowering =
  | Tail
  | Modulo_cons
  | Frames

(* How the recursion plan's [strategy] lowers a loop. *)
let lowering_of (strategy : Core_plan.Recursion.strategy option) =
  match strategy with
  | Some Tail_loop -> Some Tail
  | Some (Modulo_cons _) -> Some Modulo_cons
  | Some Frame_stack -> Some Frames
  | Some (No_loop | Suspended _) | None -> None

(* The loop [target] of the definition [r], lowered as [planned], where
   that is one of the ways [lowerings]: a tail loop's turns build nothing
   and one tail modulo cons builds in some turn; a machine's ControlIR may
   be either, for a function whose chains its constructors' fields do not
   allow is a machine too, and a machine alone has entries. *)
let shaped_loop ~unit ~lowerings r planned target =
  match planned with
  | Some lowering when List.mem lowering lowerings -> (
    match (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) target with
    | Some (Loop l) when Control_ir.Term.continues l.body <> []
      && (Control_ir.Term.entries l.body = [] || lowering = Frames) ->
      let builds = Control_ir.Term.continues_into l.body <> [] in
      let shaped = match lowering with Tail -> not builds | Modulo_cons -> builds | Frames -> true in
      if shaped then
        (* A machine resuming after none of its turns, entered by no further
           loop, is a tail loop: its calls that are no tail calls are
           ordinary recursive calls there, which no frame waits on. *)
        let tail_only = lowering = Frames && (not builds) && Control_ir.Term.entries l.body = []
                        && Control_ir.Term.resumed l.body = [] in
        Some (l, if tail_only then Tail else lowering)
      else begin
        Base.Probe.violation "control IR"
          Pp.(
            str "the ControlIR of " ++ str (Base.Table.kername_of_global r)
            ++ str
              (if builds then " builds what a tail loop does not" else " builds no constructor the plan's chains do") );
        None
      end
    | Some _ | None -> None )
  | Some _ | None -> None

(* The loop the recursion plan lowers the function [r] to, and how, where
   it lowers it in one of the ways [lowerings]. *)
let loop_of ~unit ~lowerings r =
  if Option.has_some (Base.Lifted.of_ref r) then None
  else
    shaped_loop ~unit ~lowerings r
      (lowering_of
        ((Core_plan.Recursion.strategy (Unit_plan.Context.recursion unit))
          ~pointer_fields:(Analysis.constructor_pointer_fields unit) r))
      (Control_ir.Loop.Function r)

(* The loop of the function [r], and how it is lowered, where it is one
   this module lowers. *)
let planned_loop ~unit r =
  if Base.Table.should_loopify r then loop_of ~unit ~lowerings:[Tail; Modulo_cons; Frames] r else None

(* The loop of the method made of [r], and how it is lowered, where it is
   one this module lowers. *)
let method_loop ~unit r = loop_of ~unit ~lowerings:[Tail; Modulo_cons; Frames] r

(* Why a loop the plan commits to was left as it was generated. *)
let reason = function
  | Loopify.Declined why | Left (Some why) -> why
  | Left None -> "left as generated"

let in_place = Core_plan.Recursion.in_place

(* What each parameter of the loop [l] is passed by its Continues
   ({!Control_ir.Term.parts_passed}), read with the planned representation. *)
let parts_passed ~unit l =
  Control_ir.Term.parts_passed ~pointer_fields:(Analysis.constructor_pointer_fields unit) ~copied:Analysis.constructor_copies_field
    ~cell_fields:(Analysis.constructor_cell_fields unit) ~in_place l

(* Whether every Continue of the loop [l] passes each of its parameters a
   value derived from one of them ({!Control_ir.Term.derived_passed}). *)
let derived_passed ~unit l =
  Control_ir.Term.derived_passed ~pointer_fields:(Analysis.constructor_pointer_fields unit) ~copied:Analysis.constructor_copies_field ~in_place l

(* The points a machine with a stack of frames, lowered from a body of the
   definition [origin] standing under [depth] of its binders, resumes at.
   A frame keeps the binders bound before a point that what follows reads,
   except those [available] -- the parameters of its loop every turn passes
   on unchanged, which the machine holds outside its frames -- and holds
   itself those of them its handler does not bind again: one recomputable
   from what is available, or bound again so, in turn, as the machine does
   ({!Frame}'s [rebuilt_binders]).  Of those, what follows passes on
   to a call entering the machine those it may keep as pointers: Loopify
   keeps one so where the entry takes the parameter by pointer, which
   {!Frame_storage} decides from the C++ parameters, after the plan.
   A point resumes after those of its calls the machine takes, as its
   ControlIR has it ([machine], the loop of the parameters unless that is
   an entry of another's): one held in a Core term there -- in a match a
   let binds that is run in a lambda, say -- stays an ordinary call, for
   which no frame is saved, and what follows it reads each binder where it
   was bound. *)
let resumes_of ~unit ?entry_captures ?machine ~origin ~depth ~available
    ~parameters:(first, (l : Control_ir.Term.loop)) () : Ownership_ir.Region.resumes =
  let taken =
    let body = (Option.default l machine).body in
    let left = Core_to_control.Lower_control.held_occurrences body and entries = Control_ir.Term.entries body in
    fun (c : Core_plan.Recursion.call) ->
      match c.target with
      | Entering o ->
        List.exists
          (fun (e : Control_ir.Term.loop) ->
            match e.loop with Member (o', _) -> Core.Occurrence.equal o o' | Function _ -> false)
          entries
      | Function _ | Member _ -> not (List.exists (Core.Occurrence.equal c.occurrence) left)
  in
  let rebuilt (p : Core_plan.Recursion.resume) =
    List.fold_left
      (fun rebuilt (c : Core_plan.Recursion.recomputable) ->
        if List.for_all (fun b -> available b || List.exists (Core.Binder.equal b) rebuilt) c.from then
          c.recomputed :: rebuilt
        else rebuilt )
      [] p.recomputable
  in
  { origin;
    depth;
    entry_captures;
    parameter_type =
      (fun level -> if level < first then None else Option.map snd (List.nth_opt l.parameters (level - first)));
    resume_at =
      (fun b ->
        match (Core_plan.Recursion.resumes_binding (Unit_plan.Context.recursion unit)) b with
        | [p] ->
          let calls =
            List.filter_map
              (fun (c : Core_plan.Recursion.call) ->
                if taken c then Some c.occurrence else None)
              p.after
          in
          let kept = List.filter (fun b -> not (available b)) p.live in
          let rebuilt = rebuilt p in
          let held = List.filter (fun b -> not (List.exists (Core.Binder.equal b) rebuilt)) kept in
          Some
            { calls;
              kept;
              held;
              passed =
                List.filter
                  (fun b -> List.exists (fun (q : Core_plan.Recursion.passing) -> Core.Binder.equal q.passed b) p.passes)
                  held }
        | _ -> None ) }

(* Whether the Core binder [b] is a parameter of the loop [l], whose first
   parameter is at the level [first], that every turn passes on unchanged. *)
let invariant_at (l : Control_ir.Term.loop) ~first =
  let invariant = Control_ir.Term.invariant_parameters l in
  fun (b : Core.Binder.t) -> b.level >= first && Option.default false (List.nth_opt invariant (b.level - first))

(* The loop of the function [r] where its body is lowered as a machine with
   a stack of frames as it is generated ({!lower_group}): one the
   configuration loopifies and the recursion plan lowers so, adopting at
   most one local fixpoint, as its ControlIR's entry, so that nothing
   decided after the plan leaves its calls as generated. *)
let function_machine ~unit r =
  let frames =
    Base.Table.should_loopify r
    && Option.is_empty (Base.Lifted.of_ref r)
    && Core_plan.Recursion.strategy (Unit_plan.Context.recursion unit)
         ~pointer_fields:(Analysis.constructor_pointer_fields unit) r
       = Some Core_plan.Recursion.Frame_stack
  in
  match if frames then (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) (Control_ir.Loop.Function r) else None with
  | Some (Control_ir.Term.Loop l) when List.compare_length_with (Control_ir.Term.entries l.body) 1 <= 0 -> Some l
  | Some _ | None -> None

let function_resumes ~unit r ~depth =
  Option.map
    (fun l -> resumes_of ~unit ~origin:r ~depth ~available:(invariant_at l ~first:0) ~parameters:(0, l) ())
    (function_machine ~unit r)

let method_resumes ~unit r ~inductive ~receiver ~depth =
  (* Its struct's methods are loopified where everything is, if the struct
     is merged into its module's, and as its inductive says otherwise
     ({!lower_struct_methods}): which, the method is generated before it is told. *)
  let either = Base.Table.loopify () || Base.Table.loopifies_methods_of inductive in
  let both = Base.Table.loopify () && Base.Table.loopifies_methods_of inductive in
  match method_loop ~unit r with
  | Some (l, Frames)
    when Base.Table.loopifies_method r && either && Control_ir.Term.entries l.body = []
         && Option.default false (List.nth_opt (derived_passed ~unit l) receiver) ->
    Some (resumes_of ~unit ~origin:r ~depth ~available:(invariant_at l ~first:0) ~parameters:(0, l) (), both)
  | Some _ | None -> None

(* The C++ parameter slots of what a loop is lowered from, in order, each
   standing for the parameter of the loop at its position, or for none of
   them: checked against the loop when made, so a builder handed slots
   reads each position as one of the loop's parameters, and no two slots
   as one. *)
module Slots : sig
  type t = private int option list

  (* [make l positions] are the slots [positions], where each position is
     one of [l]'s parameters and none is two slots'. *)
  val make : Control_ir.Term.loop -> int option list -> t option
end = struct
  type t = int option list

  let make (l : Control_ir.Term.loop) positions =
    let n = List.length l.parameters in
    let taken = List.filter_map Fun.id positions in
    if List.for_all (fun i -> 0 <= i && i < n) taken && List.compare_lengths (List.sort_uniq compare taken) taken = 0
    then Some positions
    else None
end

(* What building a committed loop needs beyond its loop and slots, by the
   way it is lowered: a tail loop, which parameter each Continue moves into
   its own next value ({!Ownership_ir.Region.continue_moves}); a loop tail
   modulo cons, the cells of an input it walks that it may recycle into its
   own ({!Reuse_cursor}); a machine, the one further loop its ControlIR
   enters it by, where it has one (a machine has at most one entry). *)
type machine =
  | Tail_jumps of { moves : (Core.Occurrence.t * Ownership_ir.Region.Continue_move.t list) list }
  | Cells of { cursor : Reuse_cursor.t option }
  | Frame_machine of { entry : Control_ir.Term.loop option }

(* A committed loop as it is built: the loop, the slots of what it is
   lowered from, and for each slot whether the loop varies it -- some
   Continue changes the parameter of the loop it stands for -- and whether
   every Continue passes it a value stored in what the caller passed for it
   ({!Control_ir.Term.parts_passed}); a slot standing for none of the
   loop's is neither.  Made only by {!planned_at}, so the flags and the
   strategy's input are those of the slots. *)
type planned = {
  loop : Control_ir.Term.loop;
  slots : Slots.t;
  varying : bool list;
  parts : bool list;
  machine : machine;
}

(* [l] lowered as [lowering] from what takes C++ parameters standing, in
   order, for the parameters of [l] at [positions], or for none of them;
   [None] where [positions] are not slots of [l] ({!Slots.make}), or a
   machine is entered by more than one further loop. *)
let planned_at ~unit (l : Control_ir.Term.loop) lowering positions =
  Option.map
    (fun (slots : Slots.t) ->
      let positions = (slots :> int option list) in
      let at flags = List.map (function Some i -> List.nth flags i | None -> false) positions in
      { loop = l;
        slots;
        varying = at (List.map not (Control_ir.Term.invariant_parameters l));
        parts = at (parts_passed ~unit l);
        machine =
          ( match lowering with
          | Modulo_cons ->
            Cells
              { cursor =
                  Option.bind
                    (Reuse_cursor.plan ~pointer_fields:(Analysis.constructor_pointer_fields unit) ~in_place l)
                    (fun c -> Reuse_cursor.positioned c positions) }
          | Tail ->
            Tail_jumps
              { moves =
                  List.map
                    (fun (o, moves) ->
                      ( o,
                        List.map
                          (function Some i -> List.nth moves i | None -> Ownership_ir.Region.Continue_move.Keep)
                          positions ))
                    (Ownership_ir.Region.continue_moves ~effects:(Unit_plan.Context.loop_effects unit) l) }
          | Frames -> Frame_machine {entry = List.nth_opt (Control_ir.Term.entries l.body) 0} ) } )
    (match (lowering, Control_ir.Term.entries l.body) with
     | Frames, _ :: _ :: _ -> None
     | (Frames | Tail | Modulo_cons), _ -> Slots.make l positions)

(* The position among the parameters of the loop [l] of the parameter of
   the function [r] the Core binder [b] is, where it is one. *)
let position r (l : Control_ir.Term.loop) (b : Core.Binder.t option) =
  match b with
  | Some b when GlobRef.UserOrd.equal b.origin r && b.level < List.length l.parameters -> Some b.level
  | Some _ | None -> None

let binder_of binders (id, _) = List.find_map (fun (x, b) -> if Id.equal x id then Some b else None) binders

(* A definition's parameters, held in source order, as loop lowering takes
   them: the last first, the order Loopify keeps a loop's parameters in. *)
let loop_params params = List.rev params

(* The loop the function [f] is lowered to, where it is one this module
   lowers, each of its C++ parameters standing for one of the loop's. *)
let planned ~unit (f : func) =
  match (f.shape, f.path.inner) with
  | Definition (params, _), [] ->
    let r = fst f.path.outer in
    Option.bind (planned_loop ~unit r) (fun (l, lowering) ->
        let positions = List.map (fun p -> position r l (binder_of f.binders p)) (loop_params params) in
        if List.for_all Option.has_some positions then planned_at ~unit l lowering positions else None )
  | (Definition _ | Declaration _), _ -> None

(* The jump a C++ call is, where it is made of one of the Continues
   [continues]: the arguments it passes the loop's parameters, the last
   first, as a definition stores its parameters ({!Cpp_ir.Function.shape});
   the call holds them in source order. *)
let jump continues : Analysis.call_checker = function
  | Call ({occurrence = Some o; _}, _, args) when List.exists (Core.Occurrence.equal o) continues ->
    Some (Analysis.mk_call_site (List.rev args))
  | _ -> None

(* Under [CRANE_CHECK_IR]: the [loop] the function [f] is lowered to takes
   the calls [jumped], which must be its Continues [continues]. *)
let check_jumps ~loop (f : func) ~continues ~jumped =
  if not (Analysis.made_as_planned continues jumped) then
    Base.Probe.violation "control IR"
      Pp.(
        str "the calls the " ++ str loop ++ str " of "
        ++ str (Base.Table.kername_of_global (fst f.path.outer))
        ++ str " takes are not its Continues" )

(* Whether a frame can hold a parameter passed as [mode] says, declared at
   [ty], by pointer: one borrowed of a value type
   ({!Tail.borrowed_value_param_pointee}). *)
let holdable_type ~unit mode ty = Option.has_some (Tail.borrowed_value_param_pointee unit mode ty)

(* Whether a frame can hold by pointer the parameter at declared position
   [k] of the callable [r], of Core type [ty], as [r]'s callable plan passes
   it ({!Frame_storage.passed_holdable}).  [None] where no plan states how
   [r] passes its parameters. *)
let planned_holdable ~unit r k ty =
  Option.map
    (fun modes ->
      Frame_storage.passed_holdable unit
        (Option.map (fun (m : Cpp_ir.Param_mode.t) -> m.ownership) (List.nth_opt modes k))
        ty )
    (Option.bind (Core_plan.Callable_abi.lookup unit.callables r) Core_plan.Callable_abi.modes)

(* [held k mode cty] for {!storage_at} of the machine of the callable [r], its
   loop [l], the C++ parameter at [k] passed as [mode] says, declared at [cty] and standing for the
   loop's parameter [positions] gives: as [r]'s plan passes the parameter at
   declared position [declared k] ({!planned_holdable}); where no plan says,
   or it stands for none of [l]'s, as its mode does
   ({!holdable_type}).  The two differ only under Reuse with NonAtomicRc,
   where the declared type takes any value it does not recognise as boxed
   -- an enum, or an alias of an erased type -- for a value inductive.  A
   frame spells the pointer from the declared type: one the plan holds by
   pointer that it cannot spell so is held by value, and reported under
   [CRANE_CHECK_IR]. *)
let planned_held ~unit r (l : Control_ir.Term.loop) positions ~declared k mode cty =
  match List.nth_opt positions k with
  | Some (Some i) -> (
    match planned_holdable ~unit r (declared k) (snd (List.nth l.parameters i)) with
    | Some true when not (holdable_type ~unit mode cty) ->
      Base.Probe.violation "frame storage"
        Pp.(
          str "the plan of " ++ str (Base.Table.kername_of_global r) ++ str " lends its parameter " ++ int (declared k)
          ++ str " for a frame to hold by pointer, at a declared type no pointer spells" );
      false
    | Some planned -> planned
    | None -> holdable_type ~unit mode cty )
  | Some None | None -> holdable_type ~unit mode cty

(* The parameters of every local fixpoint's lambda in [stmts], each by the
   Core binder translation records it binds, with how it is passed and the
   type it declares. *)
let fixpoint_parameters stmts =
  let found = ref [] in
  let rec fe e =
    ( match e with
    | Lambda {fixpoint = Some f; params; binders; modes; _} ->
      List.iter
        (fun (ty, x) ->
          match Option.bind x (fun x -> Option.map (fun b -> (x, b)) (List.assoc_opt x binders)) with
          | Some (x, b) ->
            let mode = List.hd (Analysis.param_modes ~what:("the local fixpoint " ^ Id.to_string f.name) modes [(x, ty)]) in
            found := (b, mode, ty) :: !found
          | None -> () )
        (List.rev params)
    | _ -> () );
    Analysis.map_expr fe fs Fun.id e
  and fs s = Analysis.map_stmt fe fs Fun.id s in
  List.iter (fun s -> ignore (fs s)) stmts;
  !found

(* The positions among the parameters of the loop [l] of those the C++
   parameters [params] of a helper lifted out for the function of a local
   fixpoint stand for, as loop lowering takes them, the last first
   ({!loop_params}): the variables the helper captures, stored
   first, stand for none, every call passing them on as they are; the rest
   for the parameters of [l] that are not void
   ({!Base.Type_util.unwritten_binder}), the last first.  [None] where they are
   not so many. *)
let lifted_positions (l : Control_ir.Term.loop) params =
  let kept =
    List.filter_map
      (fun (i, (_, ty)) -> if Base.Type_util.unwritten_binder ty then None else Some i)
      (List.mapi (fun i p -> (i, p)) l.parameters)
  in
  let captured = List.length params - List.length kept in
  if captured < 0 then None else Some (List.init captured (fun _ -> None) @ List.rev_map (fun i -> Some i) kept)

(* How the frames of a machine, its loop [l], hold its parameters and those
   of the loops its entries enter ({!Frame_storage}), as each is
   represented: a parameter of the loop by the C++ parameter of [params]
   standing for it, at its position in [positions] ([None]: it stands for
   none, and no frame holds it by pointer), passed as [modes] says, held by
   pointer where [held k mode ty] of the one at [k] passed as [mode] says, of type [ty]; one of an entered loop, where the machine
   is the function [entering]'s, as the plan of the local fixpoint the loop
   is made from passes it ({!Frame_storage.local_holdable}) -- with no
   [entering], none is held by pointer.  Under [CRANE_CHECK_IR], the
   parameter of the fixpoint's lambda in [body] binding it, the Core binder
   counting from [entering]'s parameters, must be declared at a type a
   pointer spells exactly where the plan holds it so.  The parameters'
   flags, in order, and those of the entered loops' by the Core binder. *)
let storage_at ~unit ?entering (l : Control_ir.Term.loop) positions params ~modes ~held body =
  let lambda_params = lazy (if Option.has_some entering then fixpoint_parameters body else []) in
  let of_entering (b : Core.Binder.t) = Option.cata (fun r -> GlobRef.UserOrd.equal b.origin r) false entering in
  let holdable : Frame_storage.parameter -> bool = function
    | Own i ->
      List.exists2
        (fun p (k, ((_, ty), mode)) -> p = Some i && held k mode ty)
        positions
        (List.mapi (fun k p -> (k, p)) (List.combine params modes))
    | Entered {loop; index; level} ->
      let planned = Option.has_some entering && Frame_storage.local_holdable unit loop index = Some true in
      Frame_storage.check_local index ~planned ~declared:(fun () ->
          List.exists
            (fun ((b : Core.Binder.t), mode, ty) -> of_entering b && b.level = level && holdable_type ~unit mode ty)
            (Lazy.force lambda_params) );
      planned
  in
  let storage = Frame_storage.plan ~cell_fields:(Analysis.constructor_cell_fields unit) ~in_place ~holdable l in
  let own_pointers =
    List.map (function Some i -> List.nth storage.own i = Ownership_ir.Region.Storage.Local | None -> false) positions
  in
  let entered (b : Core.Binder.t) =
    of_entering b && List.assoc_opt b.level storage.entered = Some Ownership_ir.Region.Storage.Local
  in
  (own_pointers, entered)

(* The same, of the machine of the function [f], its C++ parameters
   [params]: of a function's loop where every parameter stands for one of
   the loop's; of the loop of the local fixpoint a helper is lifted for by
   the helper's positions ({!lifted_positions}), the variables it captures
   standing for none and no parameter of an entered loop held by pointer, as
   a local machine's ({!Loopify.member_plan}).  [None] otherwise. *)
let machine_storage ~unit (f : func) params body (l : Control_ir.Term.loop) =
  let modes = Loopify.function_modes f params in
  match l.loop with
  | Member _ ->
    let r = fst f.path.outer in
    if Option.has_some (Base.Lifted.of_ref r) then
      Option.map
        (fun positions ->
          let n = List.length params in
          storage_at ~unit l positions params ~modes
            ~held:(planned_held ~unit r l positions ~declared:(fun k -> n - 1 - k))
            body )
        (lifted_positions l params)
    else None
  | Function r ->
    let positions = List.map (fun p -> position r l (binder_of f.binders p)) params in
    if not (List.for_all Option.has_some positions) then None
    else
      let n = List.length params in
      Some
        (storage_at ~unit ~entering:r l positions params ~modes
          ~held:(planned_held ~unit r l positions ~declared:(fun k -> n - 1 - k)) body)

(* The parameters of the function [r] whose machine's entry frames hold them
   by value, by the position of each among the loop's: those some turn
   varies, which the frame entering the machine carries and its handler
   binds by value, but for one a frame holds by pointer -- borrowed, of a
   value type, and passed by every turn a value lying in what the caller
   passed or held so by the storage plan ({!Tail.pointer_safe_flags},
   {!machine_storage}).  [params] are the C++ parameters, the last first,
   [modes] how each is passed, [binders] the Core binder each stands for. *)
let frame_owned_parameters ~unit r ~params ~modes ~binders =
  match function_machine ~unit r with
  | None -> []
  | Some l ->
    let positions = List.map (fun p -> position r l (binder_of binders p)) params in
    if not (List.for_all Option.has_some positions) then []
    else
      let n = List.length params in
      let modes = Analysis.param_modes ~what:(Base.Table.kername_of_global r) modes params in
      let own_pointers, _ =
        storage_at ~unit l positions params ~modes
          ~held:(planned_held ~unit r l positions ~declared:(fun k -> n - 1 - k))
          []
      in
      let invariant = Control_ir.Term.invariant_parameters l in
      let parts = parts_passed ~unit l in
      List.filter_map Fun.id
        (List.map2
           (fun (((_, ty), mode), position) own_pointer ->
             let i = Option.get position in
             let pointer =
               (List.nth parts i || own_pointer) && Option.has_some (Tail.borrowed_value_param_pointee unit mode ty)
             in
             if List.nth invariant i || pointer then None else Some i )
           (List.combine (List.combine params modes) positions)
           own_pointers )

(* The function [f], generated under the template parameters [tparams],
   lowered to the loop [l] varying the parameters [varying]; [Error why]
   where Loopify makes no loop of it -- a call passing the loop other
   arguments than it has parameters, say -- for the reason [why]
   ({!Loopify.unlowered}).  The lowerings below take the parameters as
   {!loop_params} has them. *)
let rec lower_function ~unit ~tparams (f : func) {loop = l; slots = _; varying; parts; machine} =
  match (f.shape, machine) with
  | Declaration _, _ -> Error (Loopify.Left None)
  | Definition (params, body), Cells {cursor} ->
    lower_modulo_cons ~unit ~tparams f (loop_params params) body l ?cursor ~varying ~parts
      (Control_ir.Term.continues_into l.body)
  | Definition (params, body), Frame_machine {entry} ->
    lower_frames ~unit ~tparams f (loop_params params) body l ~entry ~varying ~parts
  | Definition (params, body), Tail_jumps {moves} -> (
    let params = loop_params params in
    let continues = Control_ir.Term.continues l.body in
    let jumps = ref [] in
    let jumped e = jumps := Analysis.made_of e :: !jumps in
    let exposed = Analysis.expose_tail_calls (jump continues) body in
    match
      Tail.transform_tail ~unit ~jumped ~moves ~varying ~parts ~modes:(Loopify.function_modes f params) tparams
        (jump continues) params f.return_type exposed
    with
    | exception Analysis.Not_linearisable why -> Error (Loopify.Declined why)
    | loop -> (
      if Base.Probe.checking () then check_jumps ~loop:"tail loop" f ~continues ~jumped:(List.rev !jumps);
      match Loopify.after_tail_loop ~unit ~tparams f params loop with
      | exception Analysis.Not_linearisable why -> Error (Loopify.Declined why)
      | body -> Ok {f with shape = Definition (List.rev params, body); control = Lowered l.loop} ) )

(* The function [f] lowered to the loop [l] tail modulo cons, building the
   cells of its turns [into] around the calls they continue by. *)
and lower_modulo_cons ~unit ~tparams (f : func) params body l ?cursor ~varying ~parts into =
  let continues = Control_ir.Term.continues l.body in
  let shapes = Tmc.control_shapes into in
  let jumps = ref [] in
  let jumped e = jumps := Analysis.made_of e :: !jumps in
  let exposed = Analysis.expose_tail_calls (jump continues) body in
  match
    Loopify.modulo_cons_loop ~unit ~jumped ?cursor ~varying ~parts ~shapes ~tparams (jump continues) f params exposed
  with
  | exception Analysis.Not_linearisable why -> Error (Loopify.Declined why)
  | None -> Error (Loopify.Left None)
  | Some loop -> (
    if Base.Probe.checking () then check_jumps ~loop:"loop tail modulo cons" f ~continues ~jumped:(List.rev !jumps);
    match Loopify.after_tail_loop ~unit ~strategy:Tmc ~tparams f params loop with
    | exception Analysis.Not_linearisable why -> Error (Loopify.Declined why)
    | body -> Ok {f with shape = Definition (List.rev params, body); control = Lowered l.loop} )

(* The function [f] lowered to the machine with a stack of frames of its
   loop [l], entered by the calls made of [l]'s Continues of it, and by
   those of the entry it adopts, if it has one: the body Loopify finds of
   it ({!Loopify.frame_machine}). *)
and lower_frames ~unit ~tparams (f : func) params body (l : Control_ir.Term.loop) ~entry ~varying ~parts =
  let own = Control_ir.Term.continues_of l.loop l.body in
  let exposed = Analysis.expose_tail_calls (jump own) body in
  let parts, entered_pointers =
    match machine_storage ~unit f params body l with
    | Some (own_pointers, entered_pointers) -> (List.map2 ( || ) parts own_pointers, Some entered_pointers)
    | None -> (parts, None)
  in
  let machine () =
    match entry with
    | None -> Loopify.frame_machine ~unit ~loop:l.loop ~varying ~parts ~tparams (jump own) f params exposed
    | Some (entry : Control_ir.Term.loop) ->
      Loopify.frame_machine ~unit ~loop:l.loop ~entry:entry.loop ?entered_pointers ~varying ~parts ~tparams (jump own) f
        params exposed
  in
  match machine () with
  | exception Analysis.Not_linearisable why -> Error (Loopify.Declined why)
  | Error why -> Error why
  | Ok (machine, survived) -> (
    match Loopify.after_tail_loop ~unit ~strategy:Frame ?survived ~tparams f params machine with
    | exception Analysis.Not_linearisable why -> Error (Loopify.Declined why)
    | body -> Ok {f with shape = Definition (List.rev params, body); control = Lowered l.loop} )

(* The function a generated declaration is, with the template parameters
   it is generated under. *)
let rec function_of ?(tparams = []) : decl -> _ = function
  | Template (tparams, _, d) -> function_of ~tparams d
  | Function f -> Some (tparams, f)
  | _ -> None

let rec with_function f : decl -> decl = function
  | Template (tparams, c, d) -> Template (tparams, c, with_function f d)
  | Function _ -> Function f
  | d -> d

(* The declaration [d] with the function it is carrying the outcome [o]. *)
let with_control (o : Control_ir.Outcome.t) d =
  match function_of d with Some (_, f) -> with_function {f with control = o} d | None -> d

(* Whether Loopify loopifies the definition [r]: a method as its struct's
   methods are loopified. *)
let loopified r =
  match Unit_plan.Cpp_state.is_registered_method r with
  | Some (inductive, _) -> Base.Table.loopifies_methods_of inductive && Base.Table.loopifies_method r
  | None -> Base.Table.should_loopify r

(* Whether Loopify makes a machine with a stack of its own of the definition
   [r] and lowers the local fixpoints in its body only around that
   machine. *)
let machine ~unit r =
  loopified r
  &&
  match (Core_plan.Recursion.strategy (Unit_plan.Context.recursion unit))
    ~pointer_fields:(Analysis.constructor_pointer_fields unit) r with
  | Some (Modulo_cons _ | Frame_stack) -> true
  | Some (No_loop | Tail_loop | Suspended _) | None -> false

(* Whether Loopify lowers every local fixpoint in the body of the
   definition [r], machines included, [all_locals] saying whether that body
   is a function's, a method's or a constant's initialiser: a function it
   loopifies,
   with its loop ({!Loopify.after_tail_loop}) or, where none is made, alone
   ({!lower_locals}), or a constant it loopifies, whose initialiser runs
   its local fixpoints as a function's body does; not a helper lifted out
   of another definition.  Of any other body, an instance's member's, it
   lowers the local tail loops alone. *)
let lowers_local_machines ~all_locals r = all_locals && loopified r && not (Option.has_some (Base.Lifted.of_ref r))

(* Whether the machine of the definition [r] may adopt a local fixpoint: a
   method's adopts none ({!Loopify.transform_method_own}). *)
let adopts r = Option.is_empty (Unit_plan.Cpp_state.is_registered_method r)

(* Whether some machine may adopt the local fixpoint [occurrence] of the
   definition [owner] ({!Core_plan.Recursion.adoptable_somewhere}), the
   machine of a method excepted ({!adopts}). *)
let adopted_somewhere ~unit ~owner ~lifted occurrence =
  let plan = Unit_plan.Context.recursion unit in
  if Option.cata adopts true owner then Core_plan.Recursion.adoptable_somewhere plan ~lifted occurrence
  else Core_plan.Recursion.adoptable_by_fixpoint plan ~lifted occurrence

(* How {!local_loop} lowers the local fixpoint [member], if at all.  The
   function a fixpoint is in the flow of adopts it only where it is a
   machine itself, which a local tail loop is never lowered inside. *)
let local_lowering ~unit ~owner ~all_locals ~lifted ~member:((occurrence, _) as member) =
  match (Core_plan.Recursion.strategy_at (Unit_plan.Context.recursion unit))
    ~pointer_fields:(Analysis.constructor_pointer_fields unit) member with
  | Some Tail_loop ->
    if (Core_plan.Recursion.adoptable_by_fixpoint (Unit_plan.Context.recursion unit)) ~lifted occurrence
      || Option.cata (fun r -> machine ~unit r && adopts r) false owner then None
    else Some Tail
  | Some (Modulo_cons _ | Frame_stack)
    when (not (adopted_somewhere ~unit ~owner ~lifted occurrence))
         && Option.cata (lowers_local_machines ~all_locals) false owner ->
    Some Frames
  | Some (No_loop | Modulo_cons _ | Frame_stack | Suspended _) | None -> None

let local_resumes ~unit ~owner ~all_locals ~lifted ~member ~depth ~arity =
  (* The machine of the function [owner] adopting the fixpoint as its
     entry re-enters it with every parameter it takes, its captures among
     them: a frame of the entry's keeps whatever what follows reads. *)
  let machine = Option.bind owner (function_machine ~unit) in
  let adopted =
    match machine with
    | Some l ->
      List.find_opt
        (fun (e : Control_ir.Term.loop) -> Control_ir.Loop.equal e.loop (Member (fst member, snd member)))
        (Control_ir.Term.entries l.body)
    | None -> None
  in
  (* A machine of its own: one {!local_loop} makes, or, of a fixpoint the
     plan lowers so that it does not take, perhaps one Loopify makes of the
     Y-combinator it is then generated as, in a body it loopifies. *)
  let own =
    match local_lowering ~unit ~owner ~all_locals ~lifted ~member with
    | Some Frames -> Some true
    | Some (Tail | Modulo_cons) -> None
    | None -> (
      match (Core_plan.Recursion.strategy_at (Unit_plan.Context.recursion unit))
        ~pointer_fields:(Analysis.constructor_pointer_fields unit) member with
      | Some (Modulo_cons _ | Frame_stack) -> Some false
      | Some (No_loop | Tail_loop | Suspended _) | None -> None )
  in
  match (owner, adopted, own) with
  | Some origin, Some entered, _ ->
    Some
      ( resumes_of ~unit ~entry_captures:(arity + 1) ?machine ~origin ~depth ~available:(fun _ -> false)
          ~parameters:(depth - arity, entered) (),
        true )
  | Some origin, None, Some certain -> (
    match (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) (Control_ir.Loop.Member (fst member, snd member)) with
    | Some (Loop l) when Control_ir.Term.continues l.body <> [] ->
      (* What the body reads from outside the fixpoint is bound before the
         loop and in scope for all of it, as an invariant parameter is. *)
      let first = depth - arity in
      let invariant = invariant_at l ~first in
      Some
        (resumes_of ~unit ~origin ~depth ~available:(fun b -> b.level < first || invariant b)
          ~parameters:(first, l) (), certain)
    | Some _ | None -> None )
  | _ -> None

let local_loop ~unit ~owner ~all_locals ~lifted ~member ~tparams ~name (lam : lambda) : (stmt, Control_ir.Outcome.t) result =
  let lowering = local_lowering ~unit ~owner ~all_locals ~lifted ~member in
  let member_loop = Control_ir.Loop.Member (fst member, snd member) in
  let unlowered why = Error (Control_ir.Outcome.Failed (member_loop, why)) in
  (* A fixpoint used as more than its loop's turns
     ({!Loopify.member_escapes}) is a supported decline.  Otherwise a loop
     or machine leaving a call behind is a failure, as Loopify
     records it of the Y-combinator then left. *)
  let declined () =
    Analysis.record_outcome (Id.to_string name) (Declined Analysis.survived_generically);
    unlowered Analysis.survived_generically
  in
  match ((Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) member_loop, lowering) with
  | Some (Loop l), Some _ when Control_ir.Term.continues l.body <> [] && Loopify.member_escapes ~unit member ->
    Analysis.record_outcome (Id.to_string name) (Declined Analysis.survived_generically);
    Error (Declined (member_loop, Analysis.survived_generically))
  | Some (Loop l), Some lowering when Control_ir.Term.continues l.body <> [] -> (
    let params = List.filter_map (fun (ty, x) -> Option.map (fun x -> (x, ty)) x) (List.rev lam.params) in
    let modes = Analysis.param_modes ~what:("the local fixpoint " ^ Id.to_string name) lam.modes params in
    match Loopify.member_plan ~unit ~frames:(lowering = Frames) ~modes member params with
    | None -> unlowered "its lambda takes other parameters than its loop"
    | Some {member_varying = varying; member_parts = parts; member_moves = moves} ->
      let continues = Control_ir.Term.continues l.body in
      let jumps = ref [] in
      let jumped e = jumps := Analysis.made_of e :: !jumps in
      let exposed = Analysis.expose_tail_calls (jump continues) lam.body in
      let ret_ty = Option.default Void lam.return_type in
      let body () =
        match lowering with
        | Tail | Modulo_cons ->
          Some
            (Tail.transform_tail ~unit ~jumped ~moves ~varying ~parts ~modes tparams (jump continues) params ret_ty
               exposed)
        | Frames ->
          let nested =
            Option.cata
              (fun r ->
                List.exists (Core.Occurrence.equal (fst member))
                  (Core_plan.Recursion.adoptable_in (Unit_plan.Context.recursion unit) r))
              false owner
          in
          Loopify.local_frame_machine ~unit ~nested ~member ~name ~binders:(Analysis.lambda_binders lam) ~varying ~parts ~modes
            ~tparams (jump continues) params ret_ty exposed
      in
      match body () with
      | exception Analysis.Not_linearisable why -> unlowered why
      | None -> declined ()
      | Some body ->
        (* A call the loop was to take and did not calls a lambda that is no
           longer there: the fixpoint stays the Y-combinator Loopify
           declines. *)
        let left = Analysis.calls_checker (Core_plan.Recursion.member_calls (Unit_plan.Context.recursion unit) member) in
        if Analysis.body_exists (fun e -> Option.has_some (left e)) body then declined ()
        else begin
          if Base.Probe.checking () && lowering = Tail
             && not (Analysis.made_as_planned continues (List.rev !jumps))
          then
            Base.Probe.violation "control IR"
              Pp.(str "the calls the tail loop of the local fixpoint " ++ Id.print name
                  ++ str " jumps at are not its Continues");
          if lowering = Tail then Analysis.record_outcome (Id.to_string name) Tail;
          let loop = {lam with body = body; moved = []} in
          let moved = List.filter (fun x -> List.mem x (Analysis.free_vars_expr (Lambda loop))) lam.moved in
          let fixpoint =
            Option.map (fun (f : Cpp_ir.Expr.Local_fixpoint.t) ->
                {f with control = Lowered member_loop}) loop.fixpoint
          in
          Ok (Cpp_ir.Typed.bind_deduced name (Lambda {loop with moved = moved; fixpoint}))
        end )
  (* A loop no call continues is none: every call is where no loop takes
     it, and declines it, where Loopify reaches the fixpoint -- in a body it
     loopifies. *)
  | Some _, Some _ when Option.cata loopified false owner ->
    Analysis.record_outcome (Id.to_string name) (Declined Analysis.survived_generically);
    Error (Kept member_loop)
  | (Some _ | None), _ -> Error (Kept member_loop)

(* The positions among the parameters of the loop [l] of those the
   receiver and the parameters of the method [m], made of the function
   [r], stand for, as {!planned} reads a function's: [None] where one
   stands for none of [l]'s. *)
let method_positions r (l : Control_ir.Term.loop) (m : meth) =
  let positions =
    position r l m.receiver_binder :: List.map (fun p -> position r l (binder_of m.binders p)) m.params
  in
  if List.for_all Option.has_some positions then Some positions else None

(* What control lowering decides of the method [m], before it builds
   anything: no loop planned for it ([Unplanned]), a supported decline
   with its reason, a committed loop its receiver and parameters stand for
   none of the parameters of ([Unplaced]), or the machine input it selects:
   the loop, and the transform that builds the machine from it. *)
type method_choice =
  | Unplanned
  | Decline of Control_ir.Loop.t * string
  | Unplaced of Control_ir.Loop.t * string
  | Machine of Control_ir.Loop.t * (unit -> Analysis.field)

(* The choice for the method [m]: the struct it is a member of declared
   under [tparams], its receiver a [self_ty].  The machine is Loopify's
   method transform: a tail loop varying the receiver and the parameters
   its ControlIR varies, a loop tail modulo cons or a machine taking the
   calls its ControlIR continues by ({!Loopify.transform_method_own}),
   pointing where every call passes a value stored in what the caller
   passed ({!parts_passed}) wherever its receiver and parameters each stand
   for a parameter of the loop.  A receiver a frame cannot point at is
   declined. *)
let choose_method ~unit ~tparams ~self_ty (m : meth) =
  match Option.bind m.globref (fun r -> Option.map (fun planned -> (r, planned)) (method_loop ~unit r)) with
  | None -> Unplanned
  | Some (r, (l, lowering)) -> (
    let positions = method_positions r l m in
    let planned = Option.bind positions (planned_at ~unit l lowering) in
    (* A frame or a cell keeps a pointer to the receiver across turns, which
       one made in a turn -- a call's result, a binder of a match on one --
       does not outlive.  A tail loop parks such a receiver, before the
       turn's other arguments are evaluated: where one of them reads the
       receiver it is not lowered either. *)
    let rebuilt =
      match (lowering, positions) with
      | Tail, Some (Some i :: _) ->
        Control_ir.Term.rebuilt ~pointer_fields:(Analysis.constructor_pointer_fields unit) ~copied:Analysis.constructor_copies_field ~in_place l i
      | (Modulo_cons | Frames | Tail), _ -> []
    in
    let value_receiver =
      match (lowering, positions) with
      | (Modulo_cons | Frames), Some (Some i :: _) when not (List.nth (derived_passed ~unit l) i) ->
        Some Loopify.value_receiver
      | Tail, _ when List.exists (fun (r : Control_ir.Term.rebuilt) -> r.read_elsewhere) rebuilt ->
        Some Loopify.rebuilt_receiver_read
      | (Modulo_cons | Frames | Tail), _ -> None
    in
    let park = List.map (fun (r : Control_ir.Term.rebuilt) -> r.turn) rebuilt in
    (* A machine holds a parameter by pointer where it lies in what the
       caller passed ({!Frame_storage}), the receiver -- [_self], a pointer
       to the caller's object -- among what it passed. *)
    let pointed parts =
      match (lowering, positions) with
      | Frames, Some positions ->
        let params = (Id.of_string "_self", self_ty) :: m.params in
        let modes =
          Cpp_ir.Param_mode.receiver :: Analysis.param_modes ~what:("the method " ^ Id.to_string m.name) m.modes m.params
        in
        let held k mode ty = k = 0 || planned_held ~unit r l positions ~declared:(fun k -> k - 1) k mode ty in
        let own, _ = storage_at ~unit ~entering:r l positions params ~modes ~held m.body in
        List.mapi (fun k (part, pointer) -> part || (k > 0 && pointer)) (List.combine parts own)
      | (Frames | Modulo_cons | Tail), _ -> parts
    in
    match (value_receiver, planned) with
    | Some why, _ -> Decline (l.loop, why)
    | None, Some {varying; parts; machine; _} ->
      let parts = pointed parts in
      let cursor = match machine with Cells {cursor} -> cursor | Tail_jumps _ | Frame_machine _ -> None in
      let moves = match machine with Tail_jumps {moves} -> moves | Cells _ | Frame_machine _ -> [] in
      Machine (l.loop, fun () -> Loopify.transform_method_own ~unit ?cursor ~moves ~varying ~parts ~park ~tparams ~self_ty m)
    | None, None -> Unplaced (l.loop, "its receiver and parameters stand for none of its loop's") )

(* The method [m] as control lowering leaves it, carrying the outcome
   ({!Control_ir.Outcome}): lowered to its loop where {!choose_method}
   selects a machine and the transform makes one, otherwise as generated,
   and left to Loopify, which declines it. *)
let lower_method ~unit ~tparams ~self_ty (m : meth) : meth =
  let failed loop why = {m with control = Failed (loop, why)} in
  match choose_method ~unit ~tparams ~self_ty m with
  | Unplanned ->
    Loopify.record_unlowered_method ~unit m;
    m
  | Decline (loop, why) ->
    Analysis.record_outcome (Id.to_string m.name) (Declined why);
    {m with control = Declined (loop, why)}
  | Unplaced (loop, why) ->
    Loopify.record_unlowered_method ~unit m;
    failed loop why
  | Machine (loop, transform) -> (
    match transform () with
    | exception Analysis.Not_linearisable why -> failed loop why
    | Method m' when compare m' m <> 0 ->
      { m' with
        body = Loopify.lower_local_tail_loops ~unit ~tparams:(tparams @ m.type_params) m'.body;
        control = Lowered loop }
    | _ -> failed loop "Loopify's method transform left it" )

let lower_struct_methods ~unit ~merged inductive vars fields =
  let tparams = List.map (fun v -> ((Typename, v) : Analysis.param_kind * Id.t)) vars in
  let self_ty : ty = Pointer (Const (Entity_application (inductive, List.map Analysis.named_tvar vars, []))) in
  let loopified r =
    (if merged then Base.Table.loopify () else Base.Table.loopifies_methods_of inductive) && Base.Table.loopifies_method r
  in
  List.map
    (fun (((f, vis, tag) as field) : Analysis.phase Cpp_ir.Field.member) ->
      match f with
      | Method ({globref = Some r; _} as m) ->
        let m =
          if loopified r then lower_method ~unit ~tparams ~self_ty m
          else {m with control = Kept (Control_ir.Loop.Function r)}
        in
        (Cpp_ir.Field.Method m, vis, tag)
      | _ -> field )
    fields

(* The definition [d], a function Loopify loopifies of which no loop of
   its own is made here, for the reason [unlowered], with the local
   fixpoints in its body lowered as Loopify lowers those of such a function
   -- the ones translation left for the function's machine to adopt, which
   there is none of to adopt them -- and the outcome Loopify records of it
   recorded. *)
let lower_locals ~unit ?unlowered d =
  match function_of d with
  | Some (tparams, ({shape = Definition (params, body); _} as f)) when Base.Table.should_loopify (fst f.path.outer) ->
    let body = Loopify.lower_function_locals ~unit ~tparams (loop_params params) body in
    Loopify.record_unlowered ~unit ?unlowered f body;
    with_function {f with shape = Definition (params, body)} d
  | Some _ | None -> d

(* [lower] applied to the loop [planned] a function is lowered to, where
   it has one; a function with none is left, no loop made of it. *)
let lowered_or_left lower planned = Option.cata lower (Error (Loopify.Left None)) planned

(* The loop of the helper [r] lifted for the function of a local fixpoint,
   and how it is lowered, where it is one this module lowers: that
   member's. *)
let lifted_loop ~unit r =
  match Option.bind (Base.Lifted.of_ref r) Base.Lifted.fixpoint with
  | Some member when Base.Table.should_loopify r ->
    shaped_loop ~unit ~lowerings:[Tail; Modulo_cons; Frames] r
      (lowering_of
        ((Core_plan.Recursion.strategy_at (Unit_plan.Context.recursion unit))
          ~pointer_fields:(Analysis.constructor_pointer_fields unit) member))
      (Control_ir.Loop.Member (fst member, snd member))
  | Some _ | None -> None

let lifted_resumes ~unit r ~owner ~depth ~arity =
  match (owner, lifted_loop ~unit r) with
  | Some origin, Some (l, Frames) when Control_ir.Term.entries l.body = [] ->
    (* What the helper captures it takes as its first parameters, passed on
       unchanged by every call, as an invariant parameter is. *)
    let first = depth - arity in
    let invariant = invariant_at l ~first in
    Some
      (resumes_of ~unit ~origin ~depth ~available:(fun b -> b.level < first || invariant b) ~parameters:(first, l) ())
  | _ -> None

let lower_lifted ~unit d =
  (* The loop the plan commits the helper to, and what came of it. *)
  let decided =
    match function_of d with
    | None -> None
    | Some (tparams, f) -> (
      match f.shape with
      | Definition (params, _) ->
        Option.map
          (fun ((l : Control_ir.Term.loop), lowering) ->
            ( l.loop,
              lowered_or_left
                (lower_function ~unit ~tparams f)
                (Option.bind (lifted_positions l (loop_params params)) (planned_at ~unit l lowering)) ) )
          (lifted_loop ~unit (fst f.path.outer))
      | Declaration _ -> None )
  in
  match decided with
  | Some (_, Ok f') -> with_function f' d
  | Some (loop, Error unlowered) -> with_control (Failed (loop, reason unlowered)) (lower_locals ~unit ~unlowered d)
  | None -> lower_locals ~unit d

let lower_group ~unit decls =
  let loopified d =
    match Cpp_ir.Globrefs.declared d with Some r -> Option.has_some (planned_loop ~unit r) | None -> false
  in
  List.map
    (fun d ->
      let lowered =
        match function_of d with
        | Some (tparams, f) -> lowered_or_left (lower_function ~unit ~tparams f) (planned ~unit f)
        | None -> Error (Loopify.Left None)
      in
      match lowered with
      | Ok f -> with_function f d
      | Error unlowered -> (
        let d' = lower_locals ~unit ~unlowered d in
        match Cpp_ir.Globrefs.declared d with
        | Some r when loopified d -> with_control (Failed (Control_ir.Loop.Function r, reason unlowered)) d'
        | Some _ | None -> d' ) )
    decls


(** {1 The control check, over the finished declaration} *)

module Ir = Cpp_ir.Lowered

(* A visit of the children of a node: [expr] for expressions, [stmt] for
   statements, types skipped. *)
let visit ~expr ~stmt : Ir.phase Cpp_ir.Children.visitor = {expr; stmt; type_ = ignore}

(* Whether [stmts], closures' bodies included, make a call of one of the
   occurrences [taken]. *)
let keeps_call taken (stmts : Ir.Stmt.t list) =
  let exception Found in
  let rec v = lazy (visit ~expr:(fun e -> expr e) ~stmt:(fun s -> stmt s))
  and expr (e : Ir.Expr.t) =
    ( match e with
    | Call ({occurrence = Some o; _}, _, _) when List.exists (Core.Occurrence.equal o) taken -> raise_notrace Found
    | _ -> () );
    Cpp_ir.Children.expr (Lazy.force v) e
  and stmt s = Cpp_ir.Children.stmt (Lazy.force v) s in
  match List.iter stmt stmts with () -> false | exception Found -> true

(* Whether [stmts], outside every lambda, make a call of one of the
   occurrences [calls] as the value they return or bind, or as a whole
   statement the function returns after: one a loop's transform takes where
   it is one of the loop's turns.  A whole statement something else follows
   is a value discarded, which no transform resumes after
   ({!Core_to_control.Lower_control.tail_loop}). *)
let makes_statement_call calls (stmts : Ir.Stmt.t list) =
  let rec bare : Ir.Expr.t -> Ir.Expr.t = function Any_cast (_, e) | Move e -> bare e | Coerce _ as e -> bare (Cpp_ir.Typed.head e) | e -> e in
  let made e =
    match bare e with
    | Call ({occurrence = Some o; _}, _, _) -> List.exists (Core.Occurrence.equal o) calls
    | _ -> false
  in
  let rec list = function
    | [] -> false
    | s :: rest ->
      ( match (s, rest) with
      | (Bind_variable (_, _, e) | Return (Some e)), _ | Expression e, ([] | Return _ :: _) -> made e
      | _ -> false )
      || children s || list rest
  and children (s : Ir.Stmt.t) =
    let found = ref false in
    Cpp_ir.Subterms.stmt ~expr:ignore ~stmts:(fun ss -> if not !found then found := list ss) s;
    !found
  in
  list stmts

(* The recursive calls of the function of the loop [l], by the Core use
   each is made of. *)
let loop_calls ~unit : Control_ir.Loop.t -> Core.Occurrence.t list = function
  | Function r -> Loopify.definition_calls ~unit r
  | Member (o, m) -> (Core_plan.Recursion.member_calls (Unit_plan.Context.recursion unit)) (o, m)

(* The pointer fields of each constructor struct of [s], checked against
   those planned before rendering ({!Analysis.agree_ptr_fields}). *)
let check_pointer_fields ~unit (s : Ir.phase Cpp_ir.Struct.t) =
  let rec fields ((f, _, _) : Ir.phase Cpp_ir.Field.member) =
    match f with
    | Nested_struct (_, id, sub_fields) ->
      let data =
        List.filter_map
          (fun ((f, _, _) : Ir.phase Cpp_ir.Field.member) -> match f with Data (_, ty) -> Some ty | _ -> None)
          sub_fields
      in
      let pointers =
        List.filter_map Fun.id
          (List.mapi
             (fun i (ty : Ir.Type.t) : Analysis.ptr_field option ->
               match ty with
               | Shared_pointer (Entity_application (r, _, _)) when Base.Common.globref_equal r s.ref_ -> Some (Recursive i)
               | Shared_pointer _ -> Some (Boxed i)
               | _ -> None )
             data )
      in
      if pointers <> [] then Analysis.agree_ptr_fields unit s.ref_ (Id.to_string id) pointers;
      List.iter fields sub_fields
    | _ -> ()
  in
  List.iter fields s.fields

let check_lowered ~unit (decl : Ir.Decl.t) =
  let violation (l : Control_ir.Loop.t) what =
    Base.Probe.violation "control lowering"
      Pp.(
        str what ++ str ": "
        ++ match l with Function r -> str (Base.Table.kername_of_global r) | Member _ -> str "a local fixpoint" )
  in
  (* The loop [l], emitted as [body]: a lowering recorded as [recorded]
     allows, no call left of the turns it takes, and no call of its own left
     where it would be a turn -- a statement's whole value -- which its
     ControlIR would have missed. *)
  let emitted l ~recorded body =
    if not recorded then violation l "a loop was emitted that control lowering did not lower";
    if makes_statement_call (loop_calls ~unit l) body then
      violation l "a lowered loop still makes a call of its own where it would be a turn";
    match (Core_to_control.Lower_control.loop (Unit_plan.Context.control unit)) l with
    | Some t ->
      if keeps_call (Core_to_control.Lower_control.taken_continues t) body then violation l "a lowered loop still makes a call it takes"
    | None -> violation l "a lowered loop has no ControlIR"
  in
  (* A function or method carries its outcome, which the check reads: one
     left as generated after the plan committed it to a loop is a
     violation, and so is one never decided on that the plan commits. *)
  let carried : Control_ir.Outcome.t -> unit = function
    | Failed (l, why) -> violation l ("a loop the plan commits to was left as generated (" ^ why ^ ")")
    | Lowered _ | Declined _ | Kept _ | Generated -> ()
  in
  let never_decided l ~committed =
    if committed then violation l "the plan commits to a loop control lowering never decided on"
  in
  let function_ (f : Ir.phase Cpp_ir.Function.t) =
    match (f.shape, f.path.inner) with
    | Definition (_, body), [] -> (
      let r = fst f.path.outer in
      match f.control with
      | Lowered l -> emitted l ~recorded:true body
      | Generated -> (
        match Option.bind (Base.Lifted.of_ref r) Base.Lifted.fixpoint with
        | Some (o, m) -> never_decided (Member (o, m)) ~committed:(Option.has_some (lifted_loop ~unit r))
        | None -> never_decided (Function r) ~committed:(Option.has_some (planned_loop ~unit r)) )
      | outcome -> carried outcome )
    | (Definition _ | Declaration _), _ -> ()
  in
  (* A method carries its outcome, which the check reads. *)
  let method_ (m : Ir.phase Cpp_ir.Field.Method.t) =
    match (m.control, m.globref) with
    | Lowered l, _ -> emitted l ~recorded:true m.body
    | Generated, Some r -> never_decided (Function r) ~committed:(Option.has_some (method_loop ~unit r))
    | Generated, None -> ()
    | outcome, _ -> carried outcome
  in
  (* A local fixpoint lowered with the machine it is in is one control
     lowering kept for that machine. *)
  let fixpoint (l : Ir.phase Cpp_ir.Expr.Lambda.t) =
    match l.fixpoint with
    | Some {member = o, m; encoding = Lowered; control; _} ->
      emitted (Member (o, m)) l.body
        ~recorded:(match control with Lowered _ | Kept _ -> true | Declined _ | Failed _ | Generated -> false)
    | Some {member = (o, m) as member; encoding = Self_passing [_]; control; _} -> (
      match control with
      | Lowered l -> violation l "a loop control lowering lowered was not emitted"
      | Generated ->
        let committed =
          match (Core_plan.Recursion.strategy_at (Unit_plan.Context.recursion unit))
            ~pointer_fields:(Analysis.constructor_pointer_fields unit) member with
          | Some (Tail_loop | Modulo_cons _ | Frame_stack) -> true
          | Some (No_loop | Suspended _) | None -> false
        in
        never_decided (Member (o, m)) ~committed
      | outcome -> carried outcome )
    | Some {encoding = Self_passing _ | Knot; _} | None -> ()
  in
  let rec fields fs =
    List.iter
      (fun ((f, _, _) : Ir.phase Cpp_ir.Field.member) ->
        match f with
        | Method m | Out_of_line_declaration (Method m) -> method_ m
        | Nested_struct (_, _, fs) -> fields fs
        | _ -> () )
      fs
  in
  let rec decls : Ir.Decl.t -> unit = function
    | Template (_, _, d) -> decls d
    | Namespace (_, ds) -> List.iter decls ds
    | Function f -> function_ f
    | Struct s | Merged_struct_members s ->
      check_pointer_fields ~unit s;
      fields s.fields
    | Member_definition {member = Method m; _} -> method_ m
    | _ -> ()
  in
  decls decl;
  let rec v = lazy (visit ~expr:(fun e -> expr e) ~stmt:(fun s -> Cpp_ir.Children.stmt (Lazy.force v) s))
  and expr (e : Ir.Expr.t) =
    (match e with Lambda l -> fixpoint l | _ -> ());
    Cpp_ir.Children.expr (Lazy.force v) e
  in
  Cpp_ir.Children.decl (Lazy.force v) decl
