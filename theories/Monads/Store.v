(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The heterogeneous store behind the models of program-lifetime state
    ([Monads.Global], [Monads.STM]): cells at (location, index) keys, the
    value at a key of type [V] of its index, in any [HMap].  A new cell
    goes at [fresh], one past the largest location in use; an array is a
    run of cells from a base ([shift], [fill]).  [read_cell] and
    [write_cell] are the reads and writes every model's handler performs.
    Model-only: nothing here is extracted. *)

From Stdlib Require Import
  Classes.EquivDec
  RelationClasses
.

From ExtLib Require Import
  Structures.Reducible
.

From Crane Require Import
  Monads.Indices
  Utils.HAList
  Utils.HMap
.

Section Keys.

  Context {T : Type}.

  (** A store key: a location paired with the index typing its value. *)
  Definition pkey (J K : Type) := (J * K)%type.
  (** The type of the value stored at a key: [V] of its index. *)
  Definition pkey_type {J K} (V : K -> Type) (pk : pkey J K) := V (snd pk).
  (** Keys whose locations are of type [T]. *)
  Definition idx_key := pkey T.
  (** The type of the value stored at an [idx_key]. *)
  Definition idx_key_type {K} (V : K -> Type) (ik : idx_key K) := V (snd ik).

End Keys.

Section Cells.

  Context {T : Type}.
  Context (ltu : T -> T -> Prop).
  Context `{Ix_Correct T ltu}.
  Context {V : T -> Type}.
  Context {M : Type}.
  Context `{HMap (@idx_key T T) (idx_key_type V) M}.

  (** The location a new cell starts at: one past the largest location in
      use. *)
  Definition fresh `{Foldable M (sigT (@idx_key_type T T V))} (mem : M) : T :=
    suc (fold (fun '(existT _ (n, _) _) (acc : T) => max n acc) zero mem).

  (** The location of element [i] of an array starting at [base]. *)
  Fixpoint shift (base : T) (i : nat) : T :=
    match i with
    | O => base
    | S i' => suc (shift base i')
    end.

  (** [n] cells from [key] on, at index [idx], each holding [v]. *)
  Fixpoint fill (idx : T) (v : V idx) (key : T) (n : nat) (mem : M) : M :=
    match n with
    | O => mem
    | S n' => fill idx v (suc key) n' (add (key, idx) v mem)
    end.

  (** The value of the cell at location [loc] and index [idx], if bound. *)
  Definition read_cell (loc idx : T) (mem : M) : option (V idx) :=
    lookup (loc, idx) mem.

  (** The store with the cell at location [loc] and index [idx] set to [v]. *)
  Definition write_cell (loc idx : T) (v : V idx) (mem : M) : M :=
    add (loc, idx) v mem.

End Cells.

Section Default.

  Context {K : Type} {EQD : @EqDec K eq eq_equivalence} {V : K -> Type}.

  (** The default store: an association list keyed by index. *)
  #[global] Instance hmap_from_idx :
    HMap K V (halist K V) := @HMap_halist K V eq_equivalence _.

  (** The association-list store satisfies the [HMap] laws. *)
  #[global] Instance map_idx_correct :
    HMapOk hmap_from_idx := hmap_ok_halist K V.

End Default.
