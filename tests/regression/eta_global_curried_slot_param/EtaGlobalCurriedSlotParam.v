(** A global named as a value at a slot that takes a parameter at a function
    type grouped otherwise than the global's declaration: [twice sh h] at
    [A := nat -> nat] makes the inner [twice] write its type argument
    curried, [fn<fn<nat(nat)>(fn<nat(nat)>)>], while [sh] declares its
    function parameter flat.  The eta adapter takes the parameter as the
    slot hands it and passes it on regrouped.  Expected: [d = 13]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
Module EtaGlobalCurriedSlotParam.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).
Definition h (k : nat -> nat) : nat -> nat := fun n => k (n + 1).
Definition sh (g : (nat -> nat) -> nat -> nat) : (nat -> nat) -> nat -> nat := fun k n => g k (n + 2).
Definition d : nat := twice (twice sh h) (fun n => n) 3.
End EtaGlobalCurriedSlotParam.
Crane Extraction "eta_global_curried_slot_param" EtaGlobalCurriedSlotParam.
