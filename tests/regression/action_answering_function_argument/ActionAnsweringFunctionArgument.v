(** A polymorphic function takes an action answering a function
    [A -> B] and applies the answer in a second bind: the answer is bound at
    [A], the function's own template parameter.
    Expected: [t] prints "xy" and answers 3. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ActionAnsweringFunctionArgument.
Definition ap {A B : Type} (f : itree ioE (A -> B)) (x : itree ioE A) : itree ioE B :=
  g <- f ;; y <- x ;; Ret (g y).

Definition t : itree ioE nat := ap (print "x" ;; Ret S) (print "y" ;; Ret 2).
End ActionAnsweringFunctionArgument.

Crane Extraction "action_answering_function_argument" ActionAnsweringFunctionArgument.
