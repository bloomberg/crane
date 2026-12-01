From ITree Require Import ITree Basics.Basics Core.Subevent.

(** Failure with a value [x] describing it. *)
Variant errorE X : Type -> Type :=
| Error (x : X) : errorE X void.

Arguments Error {X} (x).

(** Fail with [x]; there is no continuation. *)
Definition error {E X A} `{errorE X -< E} (x : X) : itree E A :=
  Vis (subevent _ (Error x)) (fun (x : void) => match x with end).


