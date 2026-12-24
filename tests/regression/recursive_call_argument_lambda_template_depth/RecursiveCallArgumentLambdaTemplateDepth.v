(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [f] passes its function parameter on in one recursive call and a new
    lambda in another, which is an argument of the first.  Each lambda has its
    own closure type, so an [F &&] parameter would instantiate a new
    specialisation at every level; the parameter is a [crane::fn] wherever
    the recursive call that passes the lambda is nested.  [t = 23]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Module RecursiveCallArgumentLambdaTemplateDepth.
  Inductive tree : Type := Leaf : nat -> tree | Node : tree -> tree -> tree.
  Fixpoint sum (t : tree) : nat := match t with Leaf n => n | Node a b => sum a + sum b end.
  Fixpoint f (t : tree) (g : bool -> tree) (a : tree) {struct t} : tree :=
    match t with
    | Leaf _ => Node (g true) a
    | Node l r => f l g (f r (fun _ => t) a)
    end.
  Definition t : nat := sum (f (Node (Leaf 1) (Node (Leaf 2) (Leaf 3))) (fun _ => Leaf 5) (Leaf 7)).
End RecursiveCallArgumentLambdaTemplateDepth.
Crane Extraction "recursive_call_argument_lambda_template_depth" RecursiveCallArgumentLambdaTemplateDepth.
