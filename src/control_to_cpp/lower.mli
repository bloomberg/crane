(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A function's {!Control_ir} lowered, as the function is generated, to
    the CppIR loop the passes after it read ({!Cpp_ir.Lowered}): the bridge
    from ControlIR to the loop shapes Loopify's transforms build.  Every loop
    of the program is made here, from the plan; {!Cpp_passes.Pipeline.finish} runs
    no loop transform of its own.

    It lowers the loop of direct tail recursion of a top-level
    function ({!Control_ir.Loop.Function}) that the configuration loopifies
    ({!Base.Table.should_loopify}) and that the recursion plan lowers so
    ({!Core_plan.Recursion.Tail_loop}).  A recursive group is lowered once all
    of its members are generated, each member alone: its partners' bodies
    are spliced into its Core body ({!Core_plan.Recursion.splice_partners}).
    Its jumps are the C++ calls made of the loop's [Continue]s, by the
    occurrence each records ({!Cpp_ir.Expr.Call.signature}); the
    parameters a jump leaves alone are those every [Continue] passes on
    unchanged ({!Control_ir.Term.invariant_parameters}).  What is left to the
    C++ is how each is spelled: the arguments the call was translated with
    and the shadow each varying parameter is kept in ({!Tail}).  The local fixpoints in the
    loop are lowered as Loopify lowers them after its own transform
    ({!Loopify.after_tail_loop}).

    So is the loop of a top-level function the plan lowers tail modulo cons
    ({!Core_plan.Recursion.Modulo_cons}): its turns that build what they return
    ({!Control_ir.Term.Continue_into}) are the branches its cells are made
    in, each read along the constructors of its chain around the call its
    occurrence names ({!Tmc.branch_along}), and the others its
    jumps.  No loop is made of it, and it is left as generated, where
    Loopify's transform would do anything else with the function
    ({!Loopify.modulo_cons_loop}): adopt a local fixpoint into a machine, or
    fall back to a frame stack.

    So is the machine with a stack of frames of a function the plan lowers
    so ({!Core_plan.Recursion.Frame_stack}): the calls entering it are those made
    of its loop's [Continue]s, those it resumes after the [Continue]s in a
    [Resume]'s value ({!Loopify.frame_machine}), and the parameters its
    re-entries leave alone, which its frames do not save, those every
    [Continue] of its own passes on unchanged.  A machine whose ControlIR
    has an entry ({!Control_ir.Term.Entry}) takes the body Loopify finds
    for it -- the adopted local fixpoint's lambdas -- as its second entry,
    where that body is the entry's.  It is left as generated where Loopify's
    transform would adopt another body or leave a call behind.

    The loop of a local fixpoint of one member ({!Control_ir.Loop.Member})
    is lowered so too, as translation generates the fixpoint: the lambda it
    is declared as is that loop, in place of the pair of lambdas tying the
    knot of a Y-combinator it is otherwise generated as, which Loopify
    recognises ({!local_loop}).  So is a
    method's, once its struct's methods are generated: its receiver is the
    loop's first variable; the parameters a jump or a re-entry leaves alone
    are read off the Core binders of the receiver and the parameters, and a
    loop tail modulo cons or a machine takes the calls its ControlIR
    continues by ({!lower_struct_methods}).  The parameters a loop varies are its
    ControlIR's, and a loop with none is not lowered.

    Each entry that lowers is handed the unit it lowers in ([~unit]),
    whose configuration decides which parameters a loop holds by pointer
    ({!Frame_storage.passed_holdable}). *)

(** [function_resumes r ~depth]: the points the function [r], its body
    standing under [depth] of its binders, resumes at, where the body is
    lowered as a machine with a stack of frames as it is generated
    ({!lower_group}): one the configuration loopifies and the recursion
    plan lowers so, adopting at most the one local fixpoint its ControlIR
    enters ({!local_resumes} plans that body's), so that nothing decided
    after the plan leaves its calls as generated.  A frame keeps the
    binders bound before a point that what follows reads, except the
    parameters every turn passes on unchanged, which the machine holds
    outside its frames. *)
val function_resumes : unit:Unit_plan.Context.t -> Names.GlobRef.t -> depth:int -> Ownership_ir.Region.resumes option

(** [frame_owned_parameters r ~params ~modes ~binders]: the positions among
    the parameters of the loop of [r]'s machine ({!function_resumes}) of
    those its entry frames hold by value, so that the handler entering the
    machine owns them whatever [r]'s head lends: those some turn varies, but
    for one a frame holds by pointer.  [params] are [r]'s C++ parameters,
    the last first,
    [modes] how each is passed, [binders] the Core binder each stands for. *)
val frame_owned_parameters :
  unit:Unit_plan.Context.t ->
  Names.GlobRef.t ->
  params:(Names.Id.t * Cpp_ir.Lowered.Type.t) list ->
  modes:(Names.Id.t * Cpp_ir.Param_mode.t) list ->
  binders:(Names.Id.t * Core.Binder.t) list ->
  int list

(** [method_resumes r ~inductive ~receiver ~depth]: the points the method
    made of the function [r] in the struct of [inductive], its receiver its
    parameter [receiver] (outermost first) and its body standing under
    [depth] of its binders, resumes at, where it is lowered as a machine
    with a stack of frames ({!lower_struct_methods}): one the recursion plan lowers
    so, adopting nothing, whose turns each pass a receiver derived from the
    loop's parameters, of a function Loopify would loopify as a method; and
    whether it certainly is -- which of its struct's settings decides that,
    its being merged into its module's or not, is decided after. *)
val method_resumes :
  unit:Unit_plan.Context.t ->
  Names.GlobRef.t ->
  inductive:Names.GlobRef.t ->
  receiver:int ->
  depth:int ->
  (Ownership_ir.Region.resumes * bool) option

(** [local_resumes ~owner ~all_locals ~lifted ~member ~depth ~arity]: the
    points the local fixpoint [member] resumes at, generated in the body of
    [owner] as {!local_loop} takes it, where it is lowered as a machine with
    a stack of frames -- its body standing under [depth] of [owner]'s
    binders, the last [arity] of them its parameters -- and whether it
    certainly is: one {!local_loop} lowers so, or the entry the machine of
    [owner] adopts it as, certainly; one the plan lowers so that
    {!local_loop} leaves, perhaps, as Loopify may make one of the
    Y-combinator it is generated as. *)
val local_resumes :
  unit:Unit_plan.Context.t ->
  owner:Names.GlobRef.t option ->
  all_locals:bool ->
  lifted:Core.Occurrence.t list ->
  member:Core.Occurrence.t * int ->
  depth:int ->
  arity:int ->
  (Ownership_ir.Region.resumes * bool) option

(** [lifted_resumes r ~owner ~depth ~arity]: the points the helper [r],
    lifted out of the body of [owner] for the function of a local fixpoint,
    resumes at, where it is lowered as a machine with a stack of frames
    adopting nothing ({!lower_lifted}): its body standing under [depth] of
    [owner]'s binders, the last [arity] of them the fixpoint's parameters. *)
val lifted_resumes :
  unit:Unit_plan.Context.t ->
  Names.GlobRef.t -> owner:Names.GlobRef.t option -> depth:int -> arity:int -> Ownership_ir.Region.resumes option

(** [local_loop ~owner ~all_locals ~lifted ~member ~tparams ~name l]
    is the statement declaring the local fixpoint [name], the function
    [member] of a Core fixpoint of one member, generated in the body of the
    definition [owner], a function's, a method's or a constant's initialiser where
    [all_locals], inside the helpers
    lifted for the fixpoints [lifted], as the loop of its ControlIR, where the
    recursion plan lowers it so and Loopify would: [l] its lambda, its body
    calling the fixpoint by [name] and its type parameters [tparams], with the
    loop as its body.  A tail loop is lowered so in any body; a machine with a
    stack of frames in the body of a function or method or the initialiser of
    a constant Loopify loopifies, as Loopify
    lowers it ({!Loopify.local_frame_machine}), even where that function is a
    machine itself, whose transform takes the local machine as the closure it
    is.  The loop's lambda carries the outcome [Lowered].  [Error outcome]
    where it is not one, the outcome for the Y-combinator to carry -- kept,
    or a failure after the plan committed it: a fixpoint that may be adopted into a
    machine ({!Core_plan.Recursion.adoptable_somewhere}), a tail loop in a definition
    Loopify makes a machine with a stack of its own of, one whose loop leaves
    one of its calls behind, or that Loopify declines; it is then generated as
    the Y-combinator Loopify recognises.  A tail loop that only the function it
    is in the flow of may adopt is lowered so too: that function adopts it only
    where it is a machine. *)
val local_loop :
  unit:Unit_plan.Context.t ->
  owner:Names.GlobRef.t option ->
  all_locals:bool ->
  lifted:Core.Occurrence.t list ->
  member:Core.Occurrence.t * int ->
  tparams:Cpp_ir.Lowered.phase Cpp_ir.Template.parameters ->
  name:Names.Id.t ->
  Cpp_ir.Lowered.phase Cpp_ir.Expr.Lambda.t ->
  (Cpp_ir.Lowered.Stmt.t, Control_ir.Outcome.t) result

(** [lower_struct_methods ~merged r vars fields] is [fields], members of the struct
    of the inductive [r] of variables [vars], with each method made of a
    function the recursion plan lowers to a loop -- a tail loop, one tail
    modulo cons, or a machine with a stack -- and Loopify would loopify,
    lowered to that loop, as Loopify lowers a method: its receiver the
    loop's first variable.  Each method made of a function carries what
    came of it ({!Cpp_ir.Field.Method}'s [control]): lowered, kept where the
    configuration loopifies none of it, declined with a reason, or a
    committed loop that could not be built, which {!check_lowered} reports.
    [merged] says whether the struct is merged into its module's, whose
    members Loopify loopifies only where it loopifies everything. *)
val lower_struct_methods :
  unit:Unit_plan.Context.t ->
  merged:bool ->
  Names.GlobRef.t ->
  Names.Id.t list ->
  Cpp_ir.Lowered.phase Cpp_ir.Field.member list ->
  Cpp_ir.Lowered.phase Cpp_ir.Field.member list

(** [lower_lifted d] is the helper [d], lifted out of a body for the
    function of a local fixpoint ({!Base.Lifted.fixpoint}), lowered as a
    function is above, where Loopify would loopify it: to the loop of that
    member's ControlIR ({!Control_ir.Loop.Member}), entered by the member's
    calls, the variables the helper captures, its first parameters, passed
    on unchanged by every one of them.  A helper Loopify loopifies of which
    no loop is made has the local fixpoints in its body lowered as Loopify
    lowers them ({!Loopify.lower_function_locals}): those translation left
    for the helper's machine to adopt. *)
val lower_lifted : unit:Unit_plan.Context.t -> Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t

(** [lower_group ds] is the declarations [ds], generated for the members of
    one recursive group, in its order, with each function lowered as above
    where it is one, recording its loop ({!Cpp_ir.Function}).  A
    member Loopify loopifies of which no loop is made has the local
    fixpoints in its body lowered as {!lower_lifted} lowers a
    helper's. *)
val lower_group : unit:Unit_plan.Context.t -> Cpp_ir.Lowered.Decl.t list -> Cpp_ir.Lowered.Decl.t list

(** [check_lowered d] checks, under [CRANE_CHECK_IR], the finished
    declaration [d] against the outcome each function, method and local
    fixpoint in it carries ({!Control_ir.Outcome}): every loop emitted -- a function's, a
    method's, a local fixpoint's -- one it lowered, or, a local fixpoint's,
    one it kept for the machine it was lowered with; every definition
    emitted as generated, one it did not lower, and one it decided on where
    the recursion plan commits it to a loop -- declined before lowering, from
    the program's Core and ControlIR, never left by a lowering that could
    not make the loop; and no loop emitted still making a call of an
    occurrence one of its turns alone is made of
    ({!Core_to_control.Lower_control.taken_continues}).  It checks the constructor structs'
    pointer fields against those planned before rendering, which the
    recursion plan's tail-modulo-cons chains were read with. *)
val check_lowered : unit:Unit_plan.Context.t -> Cpp_ir.Lowered.Decl.t -> unit
