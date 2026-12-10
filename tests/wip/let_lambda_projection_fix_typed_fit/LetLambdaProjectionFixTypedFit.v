(** Crane bug: a let-bound lambda [cg] whose body passes a local fix's
    [option pt] to [oget], used once as [py (cg n)], fails the IR check:
    "a value of type option pt put in a slot of type option bool
    (destination, unrelated)": after [cg] is inlined, the fix's result
    carries the projection [py]'s result type in place of its own.  The
    C++ Crane prints without the check is right ([t = 1]).  Without the
    let ([py (oget ...)] directly), or with [None] in place of the fix,
    it passes; a two-constructor inductive in place of the record fails
    the same way.
    Found by cranefuzz (round 46, FZ_GMP FZ_FUN_POLY=0 mode, seed 46004;
    not specific to GMP).
    Expected: extraction passes [CRANE_CHECK_IR] and [t = 1]. *)
From Crane Require Import Mapping.NatInt.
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
