(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Crane bug (at 6c0d7e06d), native stack: under [Set Crane Loopify], a
    mutual fixpoint over a section variable is extracted as [_impl] lambdas
    over [_self_] arguments inside one C++ function, and their calls to
    each other stay native recursion.  The same functions with the variable
    a parameter ([par_expr], [par_query]) become top-level functions with
    an explicit stack.
      [t] ([sec_query]): 304 bytes a level at -O2; SIGSEGV past about
          27,500 ANDs with an 8 MB stack
      [u] ([par_query]): 200,000 ANDs run
    Expected: [t] runs as [u] does.

    A model of qedb's [Sql/DomainCast.v] [casts_expr], [casts_query], whose
    expressions and queries have more constructors, so wider frames: [SELECT
    CAST(1 AS d) WHERE 1 = 1 AND 1 = 1 ...] crashed past 654 terms, and past
    353 once [expression] had one more constructor.  qedb's workaround is
    the parameter form.  [t n] and [u n] are [n]. *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Crane Require Extraction.
Set Crane Loopify.
Module SectionMutualNative.
  Inductive expr : Type := ELit : nat -> expr | EAnd : expr -> expr -> expr | ECast : expr -> nat -> expr
                         | ESub : query -> expr
  with query : Type := QTable : nat -> query | QWhere : expr -> query -> query.

  (* [cc] a section variable. *)
  Section Casts.
  Variable cc : expr -> nat -> expr.
  Fixpoint sec_expr (e : expr) : expr :=
    match e with
    | ELit n => ELit n
    | EAnd a b => EAnd (sec_expr a) (sec_expr b)
    | ECast a t => cc (sec_expr a) t
    | ESub q => ESub (sec_query q)
    end
  with sec_query (q : query) : query :=
    match q with QTable n => QTable n | QWhere e q1 => QWhere (sec_expr e) (sec_query q1) end.
  End Casts.

  (* The same functions, [cc] a parameter. *)
  Fixpoint par_expr (cc : expr -> nat -> expr) (e : expr) : expr :=
    match e with
    | ELit n => ELit n
    | EAnd a b => EAnd (par_expr cc a) (par_expr cc b)
    | ECast a t => cc (par_expr cc a) t
    | ESub q => ESub (par_query cc q)
    end
  with par_query (cc : expr -> nat -> expr) (q : query) : query :=
    match q with QTable n => QTable n | QWhere e q1 => QWhere (par_expr cc e) (par_query cc q1) end.

  Definition erase (a : expr) (t : nat) : expr := a.
  (* [ELit 1 AND ... AND ELit 1], [n] ANDs, left-nested as parsed. *)
  Fixpoint chain (n : nat) (e : expr) : expr := match n with O => e | S m => chain m (EAnd e (ELit 1)) end.
  Fixpoint ands (e : expr) (acc : nat) : nat := match e with EAnd a _ => ands a (S acc) | _ => acc end.
  Definition q0 (n : nat) : query := QWhere (chain n (ECast (ELit 1) 7)) (QTable 0).
  Definition count (q : query) : nat := match q with QWhere e _ => ands e 0 | QTable _ => 0 end.

  Definition t (n : nat) : nat := count (sec_query erase (q0 n)).
  Definition u (n : nat) : nat := count (par_query erase (q0 n)).
End SectionMutualNative.
Crane Extraction "section_mutual_native" SectionMutualNative.
