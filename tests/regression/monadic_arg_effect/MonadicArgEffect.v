(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** A monadic function, or a function value of monadic codomain, runs its
    effect where it is called: its result passed to a pure operation that
    ignores it, or two results read in one expression, still run it, once
    each, in order. *)
From Corelib Require Import PrimString PrimInt63.
From Crane Require Import Mapping.Std Monad.ITree Mapping.Std.IO.
From Crane Require Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.
Local Open Scope pstring_scope.

Axiom second : int -> int -> int.

Module MonadicArgEffect.

  Definition tick (n : int) : itree ioE int := print_endline "tick" ;; Ret n.

  Definition bound (n : int) : itree ioE int :=
    x <- tick n ;; Ret (second x n).

  Definition bound_hof (f : int -> itree ioE int) (n : int) : itree ioE int :=
    x <- f n ;; Ret (second x n).

  Definition ordered (n : int) : itree ioE int :=
    x <- tick n ;; y <- tick (PrimInt63.add n 1) ;; Ret (PrimInt63.sub y x).

  Definition ordered_hof (f : int -> itree ioE int) (n : int) : itree ioE int :=
    x <- f n ;; y <- f (PrimInt63.add n 1) ;; Ret (PrimInt63.sub y x).

End MonadicArgEffect.

Import Crane.Mapping.Descriptor Crane.Mapping.Cpp List.ListNotations Crane.Cpp.
#[global] Instance second_mapping : OperationMapping (Ref (@second)) :=
  {| operation_headers := [];
     operation_cpp := Structured (Arg "b");
     operation_contract := PureOperation (uses Ignore ["a"] ++ uses ReadCanonical ["b"]) ReturnValue [] |}.

Crane Extraction "monadic_arg_effect" MonadicArgEffect.
