(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A loop written in the shape its test and its updates have.

    {ul
    {- [while (true) { if (c) { exit } rest }], or [while (true) { if (c)
       { rest } else { exit } }], where no path through [exit] falls
       through and nothing in the loop breaks out of it, is [while (!c) { rest } exit],
       and [while (c) { rest } exit]: the loop tests where it starts, [!c]
       written plainly where it can be ({!Branch_tails.negation}).  What
       follows the loop, which no turn reached, goes.  An [exit] ending
       with the loop's one [break] is the same loop, followed by [exit]'s
       other statements and then by what follows the loop.}
    {- Likewise [while (true)] over a match of two constructors on a variant
       read through a local or the receiver, one branch of which is such an
       exit reading none of what it binds: the loop runs while the variant
       holds the other constructor, testing and binding at once,
       [while (const auto *c = std::get_if<Cons>(&p->v())) { const auto
       &[x, xs] = *c; rest } exit], the pointer named after the
       constructor.}
    {- A turn's trailing [continue], at its end or at the end of a branch
       ending it, goes; an [if] whose [then] branch ends with [continue],
       followed by the rest of the turn ending as that branch does, holds
       the rest as its [else] branch, for
       {!Branch_tails.hoist_common_suffixes} to write the common end once.}
    {- In a loop's body, a local bound to a value with no effect, read only
       as the next value of a loop variable, [T k = e; ... x = k; ...] --
       the update in the body or in a branch of it -- where nothing else
       assigns, moves or redeclares what [e] reads, is the value itself:
       [... x = e; ...].}
    {- In a loop's body, a local holding a loop variable's next value and
       read before the update, [T k = e; between x = k; after], steps the
       variable first: [x = e; between after], reading [x] for [k], where
       [x] is declared at [k]'s type and holds [k]'s value wherever [k] is
       read -- [between] does not mention [x] and leaves by no jump, [after]
       does not assign it where it reads [k] -- and nothing assigns or moves [k] nor a lambda
       reads it: [uint64_t i_ = i - 1; f(arr[i_]); i = i_;] is
       [i = i - 1; f(arr[i]);].}}

    A pass of {!Pipeline}, once the mappings are instantiated: a match on a
    mapped type is a conditional by then. *)

(** Whether no path through the statements falls through: each ends with a
    [return] or a [throw]. *)
val ends : Cpp_ir.Lowered.Stmt.t list -> bool

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
