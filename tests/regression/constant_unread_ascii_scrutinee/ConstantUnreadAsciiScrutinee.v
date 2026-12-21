(** A constant's initialiser binding a character ([char] under
    [Mapping.AsciiChar]) only to take it apart into bits it never reads:
    the bits are not declared, and the variable holding the character,
    assigned and never read, was kept ([-Wunused-but-set-variable]): dead
    stores were dropped in function bodies but not in the lambda computing
    a variable's initialiser.
    Ephyra round 42.  Expected: [t] is 3. *)

From Crane Require Import Mapping.Std.NatInt Mapping.AsciiChar.
From Crane Require Extraction.
From Stdlib Require Import List Ascii.
Import ListNotations.

Module ConstantUnreadAsciiScrutinee.

Class Mon (A : Type) := { munit : A; mop : A -> A -> A }.
#[global] Instance mon_list {A : Type} : Mon (list A) := { munit := []; mop := @app A }.
Definition mconcat {A : Type} `{Mon A} (l : list A) : A := fold_right mop munit l.

Inductive term : Type := Lit : nat -> term | Add : term -> term -> term.

Definition t : nat :=
  let l : list nat :=
    let c : ascii :=
      let x := @inl bool term true in
      match x with inl _ => "a"%char | inr _ => "\"%char end in
    mconcat (match c with Ascii _ _ _ _ _ _ _ _ => @nil (list nat) end) in
  fold_right (fun (_ : term) (acc : nat) => acc + 1) 3
    (match l with [] => @nil term | [_] => @nil term | _ :: _ :: _ => [Lit 0] end).

End ConstantUnreadAsciiScrutinee.

Crane Extraction "constant_unread_ascii_scrutinee" ConstantUnreadAsciiScrutinee.
