(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The normalized program: the frozen program ({!Core_passes.Phase.frozen})
    through the normalization schedule, which is the form per-unit analysis,
    planning and lowering read.  This module owns the schedule and the only
    way to make a normalized program: every backend entry point takes a
    {!t}, so none can be handed a structure some other function rewrote.

    The schedule ({!pass_names}) gives each definition a parameter at every
    arrow of its type ({!Normalize.eta_expand}), puts its let-bound lambdas
    as they are generated ({!Normalize.let_lambdas}), makes its applications
    canonical ({!Core_passes.Spines}), then ({!Normalize.structure}) splices
    the partners of each loopified function into it and binds each call a
    function Loopify transforms makes to its own recursive group, where it
    is evaluated strictly and not in tail position, to a temporary of its
    own, in evaluation order, and checks the applications are still
    canonical.  It runs on the frozen program and so solves nothing: a
    temporary whose type the call does not say is given an open annotation.
    Under [CRANE_CHECK_IR] the result is a fixed point of the schedule and no
    two of its terms are one occurrence ({!Core_passes.Phase.check_normal_form}). *)

type t

(** The names of the schedule's passes, in order: the ones
    {!normalize} runs and traces under the stage [normalize]. *)
val pass_names : string list

(** [normalize lowering p] runs the schedule over [p], [lowering] answering
    what normalization asks of the lowering that comes after it. *)
val normalize : Normalize.lowering -> Core_passes.Phase.frozen Core_passes.Phase.program -> t

(** The normalized structure. *)
val structure : t -> Core.Program.t

(** What normalizing decided about the partners of the program's loopified
    functions. *)
val splices : t -> Core_passes.Splices.t

(** Each top-level module of the program, as a normalized program of its
    own: selecting modules does not normalize again. *)
val modules : t -> (Names.ModPath.t * t) list

(** [recursion ~suspension groups p] is {!Recursion.analyze} of [p]. *)
val recursion : suspension:Recursion.suspension -> Recursive_groups.t -> t -> Recursion.t

(** The supply the program's open annotations are drawn from
    ({!Core_passes.Phase.open_supply}), which lowering goes on drawing
    from. *)
val opens : t -> Base.Core_util.Supply.t
