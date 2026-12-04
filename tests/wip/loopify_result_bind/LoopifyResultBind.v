(** Loopify decline, found extracting qedb with [Set Crane Loopify]: its
    frontend and compiler ([Cli/Translate.v]'s [value_to_ir],
    [Backend/Expr.v]'s [compile_scalar]) recurse inside an error monad's
    bind, so each self-call after the first sits in a continuation, and
    Loopify gives up: [loopify: cannot linearise eval (a self-call survived
    the transform)], an error here under [Set Crane Loopify Strict].
    Expected: the extraction loopifies [eval], and [m = Some 6].  Present
    at fc591f524. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt.

Module LoopifyResultBind.

Inductive expr := Lit : nat -> expr | Add : expr -> expr -> expr | Bad : expr.

Definition bind {A B} (r : option A) (k : A -> option B) : option B :=
  match r with Some a => k a | None => None end.

Fixpoint eval (e : expr) : option nat :=
  match e with
  | Lit n => Some n
  | Add a b => bind (eval a) (fun x => bind (eval b) (fun y => Some (x + y)))
  | Bad => None
  end.

Definition m : option nat := eval (Add (Lit 1) (Add (Lit 2) (Lit 3))).

End LoopifyResultBind.

Set Crane Loopify.
Set Crane Loopify Strict.
Crane Extraction "loopify_result_bind" LoopifyResultBind.
