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
    {- In a loop's body, a local bound to a value with no effect, read only
       as the next value of a loop variable,
       [T k = e; ... x = k; ...], where nothing in between assigns what [e]
       reads, is the value itself: [... x = e; ...].}}

    A pass of {!Pipeline}, once the mappings are instantiated: a match on a
    mapped type is a conditional by then. *)

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
