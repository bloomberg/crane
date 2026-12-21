(** Under [Set Crane Loopify], [ie]'s [Sub] branch passes the by-value
    parameter [env] to the partner [ilst] (from [ispec] spliced into it)
    and captures it in the closure [ie env] beside that call.  [ie]'s frame
    machine resumes only after calls of [ie] itself; a call of a partner
    saves no frame, so [env] is read again after it and is copied into
    [ilst], not moved.  Found in qedb (Sql.Syntax.with_inline /
    reads_query: every WITH query read an emptied environment).
    Expected: [t1 = 6] (3 + 3). *)
From Stdlib Require Import List.
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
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
