From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import List.

(* A type written at an alias of a type holding the erased one, [list token]
   where [token] is a dependent pair in a functor, is one values are converted
   to: its inductive keeps its conversion between instantiations. *)
Module ErasedAliasElementConversion.

Module Type Symbols.
  Parameter terminal : Type.
  Parameter value : terminal -> Type.
End Symbols.

Inductive tree (A : Type) :=
| Leaf
| Node (l : tree A) (x : A) (r : tree A).
Arguments Leaf {A}.
Arguments Node {A} l x r.

Module TokenDefs (S : Symbols).
  Definition token := { t : S.terminal & S.value t }.
  Definition count (xs : list token) := length xs.
  Definition is_leaf (t : tree token) := match t with Leaf => true | Node _ _ _ => false end.
  Fixpoint left_length (t : tree token) (n : nat) : nat :=
    match t with Leaf => n | Node l _ _ => left_length l (S n) end.
  Fixpoint right_length (t : tree token) (n : nat) : nat :=
    match t with Leaf => n | Node _ _ r => right_length r (S n) end.
End TokenDefs.

Module Concrete <: Symbols.
  Definition terminal := bool.
  Inductive payload (t : terminal) : Type := Payload : nat -> payload t.
  Definition value := payload.
End Concrete.

Module D := TokenDefs Concrete.

Definition token0 : D.token := existT Concrete.value true (Concrete.Payload true 1).

Fixpoint tokens (n : nat) (acc : list D.token) : list D.token :=
  match n with 0 => acc | S k => tokens k (token0 :: acc) end.
Fixpoint left_tree (n : nat) (acc : tree D.token) : tree D.token :=
  match n with 0 => acc | S k => left_tree k (Node acc token0 Leaf) end.
Fixpoint right_tree (n : nat) (acc : tree D.token) : tree D.token :=
  match n with 0 => acc | S k => right_tree k (Node Leaf token0 acc) end.

Definition count (xs : list {t : Concrete.terminal & Concrete.value t}) := D.count xs.
Definition left_length (t : tree {t : Concrete.terminal & Concrete.value t}) := D.left_length t 0.
Definition right_length (t : tree {t : Concrete.terminal & Concrete.value t}) := D.right_length t 0.

Definition list_run (n : nat) := count (tokens n nil).
Definition left_run (n : nat) := left_length (left_tree n Leaf).
Definition right_run (n : nat) := right_length (right_tree n Leaf).

End ErasedAliasElementConversion.

Set Crane Loopify.
Crane Extraction "erased_alias_element_conversion" ErasedAliasElementConversion.
