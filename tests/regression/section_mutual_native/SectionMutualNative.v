(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Crane bug (at 6c0d7e06d), native stack: under [Set Crane Loopify], a
    mutual fixpoint over a section variable is extracted as [_impl] lambdas
    over [_self_] arguments inside one C++ function, whose calls to each
    other stay native recursion.  The same functions with the variable a
    parameter are top-level functions with an explicit stack.  At -O2 with
    an 8 MB stack:
      [t] ([sec_query]): SIGSEGV past about 261,000 ANDs (32 bytes a level)
      [u] ([par_query]): 2,000,000 ANDs run
    Expected: [t] runs as [u] does.

    A model of qedb's [Sql/DomainCast.v] [casts_expr], [casts_query], whose
    types have many more constructors, so wider frames: an AND chain in a
    query with a CAST to a domain crashed past 654 terms, and past 353 once
    [expression] had one more constructor.  qedb's workaround is the
    parameter form.  [t n] and [u n] are [n + 1]. *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Crane Require Extraction.
Set Crane Loopify.
Module SectionMutualNative.
  Inductive expr : Type := ELit : nat -> expr | EAnd : expr -> expr -> expr | ESub : query -> expr
  with query : Type := QTable : nat -> query | QWhere : expr -> query -> query.

  (* [leaf] a section variable. *)
  Section Walk.
  Variable leaf : nat -> nat.
  Fixpoint sec_expr (e : expr) : nat :=
    match e with ELit n => leaf n | EAnd a b => sec_expr a + sec_expr b | ESub q => sec_query q end
  with sec_query (q : query) : nat :=
    match q with QTable n => n | QWhere e q1 => sec_expr e + sec_query q1 end.
  End Walk.

  (* The same functions, [leaf] a parameter. *)
  Fixpoint par_expr (leaf : nat -> nat) (e : expr) : nat :=
    match e with ELit n => leaf n | EAnd a b => par_expr leaf a + par_expr leaf b | ESub q => par_query leaf q end
  with par_query (leaf : nat -> nat) (q : query) : nat :=
    match q with QTable n => n | QWhere e q1 => par_expr leaf e + par_query leaf q1 end.

  (* [0 AND 0 AND ...], [n] ANDs, nested to the left as a parser does. *)
  Fixpoint chain (n : nat) (e : expr) : expr := match n with O => e | S m => chain m (EAnd e (ELit 0)) end.
  Definition t (n : nat) : nat := sec_query S (QWhere (chain n (ELit 0)) (QTable 0)).
  Definition u (n : nat) : nat := par_query S (QWhere (chain n (ELit 0)) (QTable 0)).
End SectionMutualNative.
Crane Extraction "section_mutual_native" SectionMutualNative.
