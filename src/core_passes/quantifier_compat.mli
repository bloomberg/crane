(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Quantifiers erased back to the shapes the back end reads, the first of
    the Core passes while lowering does not spell them: a temporary bridge.

    {ul
    {- [Forall T, body] is the arrow [Erased Type_argument -> body], every
       quantified variable ({!Core.Type.Bound}) in it [Unknown];}
    {- [Type_lambda (fun T => e)] is the lambda [fun (_ : Erased) => e], a
       term binder of its own again;}
    {- [Instantiate (h, T)] is [h] applied to the erased value of a type
       argument, merged into the application it heads: [h T e] is the one
       call [h _ e].}}

    That is the program extraction made before it read quantifiers. *)

(** [type_ t] is [t] with every quantifier erased; [t] itself when it holds
    none, so a metavariable it shares stays shared. *)
val type_ : 'p Core.Type.at -> 'p Core.Type.at

(** The program with every quantifier, type abstraction and instantiation
    erased.  Under [CRANE_CHECK_IR] it checks that none is left. *)
val structure : Core.Program.extracted -> Core.Program.extracted
