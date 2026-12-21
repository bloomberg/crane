(** Under [Set Crane Loopify], [refs] calls its local fixpoint [all] from
    two match branches, once in tail position ([Fn]) and once after a
    direct call to [refs] ([Inn]); [all] calls back into [refs].  The
    machine adopts [all] as a second entry, so Normalize must bind the
    non-tail call to [all] in the let's body like a call to [refs]:
    otherwise it stays inside the expression after the first call, no frame
    resumes after it, and the machine is declined, its fallback reading the
    const reference parameter through [v_mut()] and moving out of it.
    Expected: compiles; [refs t] is ["a"; "b"; "c"]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Corelib Require Import PrimString.
From Stdlib Require Import List.
Import ListNotations.

Module LoopifyConstParamVmut.

Inductive expr :=
| Col : PrimString.string -> expr
| Lit : expr
| Fn : nat -> list expr -> expr
| Inn : expr -> list expr -> expr.

Fixpoint refs (e : expr) : list PrimString.string :=
  let fix all (xs : list expr) : list PrimString.string :=
    match xs with [] => [] | x :: tl => refs x ++ all tl end in
  match e with
  | Col r => [r]
  | Fn _ xs => all xs
  | Inn a ys => refs a ++ all ys
  | _ => []
  end.

Definition t : expr := Inn (Col "a"%pstring) [Fn 0 [Col "b"%pstring; Lit]; Col "c"%pstring].

End LoopifyConstParamVmut.

Set Crane Loopify.
Crane Extraction "loopify_const_param_vmut" LoopifyConstParamVmut.
