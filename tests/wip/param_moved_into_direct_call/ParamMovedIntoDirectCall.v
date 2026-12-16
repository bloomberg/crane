(** Crane bug: under [Set Crane Loopify], a by-value parameter of a
    mutual block is moved into a direct call to a sibling while the same
    branch reads it again.  Here [ie]'s [Sub] branch calls [ispec env s]
    and the loopified body reads [env] after the move; the IR check
    (CRANE_CHECK_IR=1, as tests/wip sets) stops with
      Crane IR check (moved value read): in ...ParamMovedIntoDirectCall.ie,
      env is read after it is moved
    Without the check (qedb's build), the emitted code for the same
    shape was
      Query_spec::queryspecification(d, with_inline_list(std::move(env), *l),
        ListDef::map(..., [=](Table_ref x) { return with_inline_from(env, x); }, *from), ...)
    and [env] is empty in the later arguments; the same for
      reads_query(std::move(bound), *a).app(reads_query(bound, *b))
    Found in qedb (Sql.Syntax.with_inline / reads_query: every WITH failed
    at run time).  Without [Set Crane Loopify] the code is correct
    ([env] is a const reference).
    Expected: extraction succeeds, [t1 = 6] (3 + 3).
    Actual: the IR check error above. *)
From Stdlib Require Import List.
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt.
Import ListNotations.

Module ParamMovedIntoDirectCall.

Inductive expr : Type :=
| Leaf (n : nat)
| Node (a b : expr)
| Sub (s : spec)
| Bind (ns : list nat) (es : list expr) (b : expr)
with spec : Type :=
| Spec (l : lst) (fs : list expr)
with lst : Type :=
| Star
| Items (xs : list expr).

Fixpoint ie (env : list nat) (e : expr) {struct e} : expr :=
  match e with
  | Leaf n => Leaf (n + length env)
  | Node a b => Node (ie env a) (ie env b)
  | Sub s => Sub (ispec env s)
  | Bind ns es b =>
      Bind ns
        ((fix go (prev : list nat) (xs : list expr) : list expr :=
            match xs with
            | [] => []
            | x :: tl => ie (prev ++ env) x :: go (0 :: prev) tl
            end) [] es)
        (ie (ns ++ env) b)
  end
with ispec (env : list nat) (s : spec) {struct s} : spec :=
  match s with Spec l fs => Spec (ilst env l) (map (ie env) fs) end
with ilst (env : list nat) (l : lst) {struct l} : lst :=
  match l with Star => Star | Items xs => Items (map (ie env) xs) end.

Definition total (e : expr) : nat :=
  match e with
  | Sub (Spec (Items xs) fs) =>
      fold_left (fun a x => match x with Leaf n => a + n | _ => a end) (xs ++ fs) 0
  | _ => 0
  end.

Definition t1 : nat := total (ie [1; 2; 3] (Sub (Spec (Items [Leaf 0]) [Leaf 0]))).

End ParamMovedIntoDirectCall.

Set Crane Loopify.
Crane Extraction "param_moved_into_direct_call" ParamMovedIntoDirectCall.
