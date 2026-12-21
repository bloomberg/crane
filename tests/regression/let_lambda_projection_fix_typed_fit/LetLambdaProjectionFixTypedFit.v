(** Regression: a let-bound lambda [cg] whose body passes a local fix's
    [option pt] to [oget], used as [py (cg n)].  The lambda was lowered
    under the enclosing function's return type ([bool]) rather than its
    binder's signature, so [oget] was instantiated at [bool] and the fix's
    [option pt] put in an [option bool] slot, failing the IR check (typed
    fit, destination, unrelated).  A binder stating a signature is now what
    the lambda returns into: [oget<pt>], and [t = 1].
    Found by cranefuzz (round 46, FZ_GMP FZ_FUN_POLY=0 mode, seed 46004). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module LetLambdaProjectionFixTypedFit.
Record pt : Type := mkpt { px : nat; py : bool }.
Definition oget {A : Type} (m : option A) (d : A) : A :=
  match m with None => d | Some x => x end.

Definition z (n : nat) : bool :=
  let cg := fun _ : nat =>
    oget (let fix go (l : list nat) {struct l} : option pt :=
            match l with [] => None | _ :: _ => Some (mkpt 0 false) end
          in go []) (mkpt 0 true) in
  py (cg n).

Definition t : nat := if z 3 then 1 else 2.
End LetLambdaProjectionFixTypedFit.

Crane Extraction "let_lambda_projection_fix_typed_fit" LetLambdaProjectionFixTypedFit.
