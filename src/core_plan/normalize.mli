(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Normalized bodies: in a function that will be loopified, every call to
    its own recursive group that sits at a strictly evaluated, non-tail
    position is bound to a variable before the expression that uses it, in
    evaluation order.  The loop transform then meets recursive calls only as
    [auto r = f(...);] statements, a tail [return f(...)], or the last
    recursive argument of a constructor that builds a cell -- what tail modulo
    cons rewrites.

    Core is pure and strict, so binding an argument before its application
    preserves meaning; nothing is taken out of a branch, a lambda body or a
    let body, which may not run.  What follows a match bound to a variable
    is copied into its branches instead ({!into_branches}), so the calls
    ending them are turns too. *)

(** What normalization asks of lowering, which comes after it and so cannot
    be named here: the Core type a global application yields
    ({!Core_to_cpp.Calls.core_app_result_type}), whether a method's return
    type has no C++ spelling ({!Core_to_cpp.Lower_expr.return_type_is_erased}), and the
    suspension rules splicing keeps ({!Core_to_cpp.Suspension.suspension}).
    The driver builds it from its translation context. *)
type lowering = {
  app_result_type : Core.Expr.t -> Core.Expr.t list -> Core.Type.t option;
  return_type_is_erased : Names.Id.t list -> Core.Type.t -> bool;
  suspension : Recursion.suspension;
}

(** [eta_expand s] gives every definition in [s] a parameter at each arrow
    of its type, applying the body it writes to the ones it leaves out: the
    body translation generates, here once for every consumer instead of
    re-derived by each.  It runs first in {!Core_plan.Normal_form}, so the calls
    {!structure} names are those of that body.

    Before that, a partial application of a definition that computes ahead
    of the parameters it leaves out -- [mk fs] of [mk fs := fold_right
    compose id fs] -- is replaced by the definition's body at the arguments
    written, so the computation is made once where the application stands,
    as in Rocq, and not again at every application of the closure the
    eta-expanded definition would have been wrapped in.  How many value
    parameters a callee takes is read off [types], the frozen program's
    index ({!Core_passes.Phase.types}). *)
val eta_expand : types:Core_passes.Phase.type_index -> Core.Program.t -> Core.Program.t

(** [let_lambdas s] puts every let-bound lambda in [s]'s definitions as it is
    generated ({!Elaborate.generated_definition}): an alias of a
    polymorphic function inlined, one used at a single instance bound at it,
    one bound as a value eta-expanded.  It runs after {!eta_expand} and
    before {!structure}, which then names the calls an inlined alias
    makes. *)
val let_lambdas : Core.Program.t -> Core.Program.t

(** [into_branches ~opens ~fresh ~rty (id, ty, occ) branches rest]: the branches
    of [let id : ty := match _ with branches in rest] ([occ] the let's) with
    what follows the match copied into each, after the branch's own lets:
    [p => let id : ty := b in rest], each branch now of type [rty], the type
    of [rest].  The first branch keeps [rest], [id] and [occ]; every other
    gets a copy of [rest] with fresh occurrences ({!Copy.copy}, its open
    annotations drawn from [opens]), its
    temporaries, [id] if one, renamed by [fresh], and a let occurrence of its
    own.  [None] where the copies would add more than a fixed budget of
    nodes. *)
val into_branches :
  opens:Base.Core_util.Supply.t ->
  fresh:(unit -> Core.Binder_name.t) ->
  rty:Core.Type.t ->
  Core.Binder_name.t * Core.Type.t * Core.Occurrence.t ->
  Core.Match.Branch.t array ->
  Core.Expr.t ->
  Core.Match.Branch.t array option

(** [structure p] normalizes every loopified fixpoint group in [p], a
    frozen program ({!Core_plan.Normal_form}), once each partner a loopified
    function is to have inlined is spliced into it
    ({!Recursion.splice_partners}), and records what splicing
    decided. *)
val structure : lowering -> Core_passes.Phase.normalizing -> Core_passes.Phase.normalizing
