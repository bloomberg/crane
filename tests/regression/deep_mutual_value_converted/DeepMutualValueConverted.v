From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import List.

(* A value of a mutual block reaching a use of it at another instantiation is
   converted in one loop over the whole block: nesting that alternates between
   its inductives must not overflow the stack any more than a long list. *)
Module DeepMutualValueConverted.

Module Type Symbols.
  Parameter terminal : Type.
  Parameter value : terminal -> Type.
End Symbols.

(* [mark] holds nothing of the block, though it belongs to it. *)
Inductive tree (A : Type) := Node (x : A) (m : mark A) (f : forest A)
with forest (A : Type) := FNil | FCons (t : tree A) (f : forest A)
with mark (A : Type) := NoMark | Mark (x : A) (t : list A).
Arguments Node {A} x m f.
Arguments FNil {A}.
Arguments FCons {A} t f.
Arguments NoMark {A}.
Arguments Mark {A} x t.

Module TokenDefs (S : Symbols).
  Definition token := { t : S.terminal & S.value t }.
  (* The depth along first children, plus 1 for each mark. *)
  Fixpoint depth (fuel : nat) (t : tree token) (n : nat) : nat :=
    match fuel with
    | 0 => n
    | S fuel =>
      match t with
      | Node _ m f =>
        let n := match m with NoMark => S n | Mark _ l => S (S n) + length l end in
        match f with FNil => n | FCons t' _ => depth fuel t' n end
      end
    end.
  Fixpoint width (f : forest token) (n : nat) : nat :=
    match f with FNil => n | FCons _ f' => width f' (S n) end.
End TokenDefs.

Module Concrete <: Symbols.
  Definition terminal := bool.
  Inductive payload (t : terminal) : Type := Payload : nat -> payload t.
  Definition value := payload.
End Concrete.

Module D := TokenDefs Concrete.
Definition token0 : D.token := existT Concrete.value true (Concrete.Payload true 1).

Fixpoint deep (n : nat) (acc : tree D.token) : tree D.token :=
  match n with 0 => acc | S k => deep k (Node token0 NoMark (FCons acc FNil)) end.
Fixpoint wide (n : nat) (acc : forest D.token) : forest D.token :=
  match n with 0 => acc | S k => wide k (FCons (Node token0 NoMark FNil) acc) end.

Definition depth (fuel : nat) (t : tree {t : Concrete.terminal & Concrete.value t}) := D.depth fuel t 0.
Definition width (f : forest {t : Concrete.terminal & Concrete.value t}) := D.width f 0.

Definition marked : tree D.token := Node token0 (Mark token0 (cons token0 (cons token0 nil))) FNil.
Definition deep_run (n : nat) := depth (S n) (deep n marked).
Definition wide_run (n : nat) := width (wide n FNil).

Example deep_value : deep_run 3 = 7. Proof. reflexivity. Qed.
Example wide_value : wide_run 3 = 3. Proof. reflexivity. Qed.

End DeepMutualValueConverted.

Set Crane Loopify.
Crane Extraction "deep_mutual_value_converted" DeepMutualValueConverted.
