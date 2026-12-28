(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A recursive function specialized to the lambda a definition passes it,
    and the specialized body simplified where its arguments are known.

    A definition whose whole body is a call [f .. (fun x => b) ..] to a
    recursive function that passes that parameter unchanged to every
    recursive call becomes a copy of [f] with the lambda in place of the
    parameter: [interp h := iter (fun t => match observe t with ..)] becomes
    a fixpoint of its own -- only where the copy can be the definition's own
    fixpoint, its other arguments being the definition's parameters, since a
    fixpoint left local is not suspended the way a corecursive one must be.
    The copy is then simplified with two rewrites, neither of which knows
    any particular function:

    - a call to a global with a known constructor among its arguments -- a
      constructor, or a definition that is one, like [Ret x] -- is unfolded,
      and kept only if what it reduces to is smaller: [bind (Ret x) k]
      unfolds through [bind], [subst] and [observe] to [k x];
    - a call with a match among its arguments, the others being values, is
      pushed into the match's branches, and kept only if some branch then
      unfolds.

    Unfolding a corecursive function evaluates, where its argument is
    already a value, what its cofixpoint would have evaluated when first
    observed, so the tree is the same tree, node for node.  The copy is a
    fixpoint of the definition itself, which Crane suspends as it does any
    other.  A definition no rewrite shrinks is left exactly as it was.

    Every other definition, and every member of a recursive group, has its
    calls of a fixpoint whose body first matches on a parameter, given a
    constructor at that parameter, reduced -- [[n] ++ r] is [n :: r] --
    where that shrinks it: each step of the fixpoint takes the
    constructor's field to its recursive call, so the reduction ends, and
    the unfolding budget bounds it besides.  A call of the fixpoint in the
    body it unfolds to names it at the type arguments of the call unfolded.

    One of the Core passes run before the program is frozen
    ([core_passes] in [extract_env.ml]), after {!Dedup}. *)

(** Every top-level definition of the structure, those inside its modules
    included, specialized and simplified where that shrinks it. *)
val structure : Core.Program.extracted -> Core.Program.extracted

(** Every member of a recursive group that is loopified
    ({!Base.Table.should_loopify}) with each call of a definition that is no
    fixpoint unfolded where one of its arguments is a closure calling the
    group and the unfolding takes such a call out of every closure: [bind
    (eval a) (fun x => .. eval b ..)] becomes a match on [eval a], so that
    each call of [eval] is a step of its loop rather than a call from a
    continuation the loop never runs.  In the body of a local fixpoint of
    any definition that is loopified, a call of the fixpoint's own functions
    is taken out of closures alike.  The unfolded call is normalized on its
    own.  A pass of its own, after {!Knot}, which ties the knot of a
    well-founded recursion -- a closure passed to a functional -- its own
    way, into the functional's body with each call of the closure a call of
    the function. *)
val continuations : Core.Program.extracted -> Core.Program.extracted

(** A definition of the structure: a term and its type, or a fixpoint of
    one function. *)
type def =
  | Term of Core.Expr.extracted * Core.Type.extracted
  | Fix of Core.Recursion.Definition.extracted

(** The structure's definitions, those inside its modules included. *)
val definitions : Core.Program.extracted -> def Core.Ref.User.Map.t

(** The body of the global a use names, where it may be unfolded, at the
    type arguments the use wrote: [None] for a mapped global, and where the
    use did not write an argument for every variable its type mentions. *)
val body_of : def Core.Ref.User.Map.t -> Core.Global_use.extracted -> Core.Expr.extracted option

(** [instantiate b args]: [b] applied to [args], its leading lambdas
    instantiated: a value argument substituted, any other bound once by a
    [let] where its parameter is read more than once.  Arguments past [b]'s
    lambdas stay applied; [None] where there are fewer arguments than
    lambdas. *)
val instantiate : Core.Expr.extracted -> Core.Expr.extracted list -> Core.Expr.extracted option
