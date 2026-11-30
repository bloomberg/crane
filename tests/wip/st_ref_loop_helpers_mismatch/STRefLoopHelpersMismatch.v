(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Ephyra round 34 (FZ_ST + FZ_ARRAYS): [t_1] is 58 in Rocq ([vm_compute])
    and 2 in C++.  [st_1] nests [let fix] loop helpers over references: a
    helper writing its reference after a non-tail recursive call, called
    from inside another helper that creates a reference per turn, under
    [Set Crane Loopify].  Not minimised (each half alone agrees).
    Pre-existing: the same at main (438a5f690). *)

From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List ZArith NArith Ascii Strings.String Sumbool Compare_dec.
Import ListNotations.
Local Open Scope nat_scope.
Infix "mod" := Nat.modulo (at level 40, no associativity).
Infix "/" := Nat.div.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Monads.ITree Monads.Error Monads.Indices.
From Crane Require Monads.ST.
Import Monads.
Local Open Scope monad_scope.
Set Crane Loopify.

Module STRefLoopHelpersMismatch.

Inductive tree : Type := Leaf : tree | Node : tree -> nat -> tree -> tree.
Record pt : Type := mkpt { px : nat; py : bool }.
Fixpoint tree_obs (t : tree) : nat :=
  match t with
  | Leaf => 1
  | Node l v r => (tree_obs l * 7 + v + tree_obs r * 3) mod 10007
  end.
Fixpoint tins (n : nat) (t : tree) : tree :=
  match t with
  | Leaf => Node Leaf n Leaf
  | Node l v r => if Nat.ltb n v then Node (tins n l) v r else Node l v (tins n r)
  end.
Class Sz (A : Type) := { sz : A -> nat }.
#[global] Instance sz_nat : Sz nat := { sz n := n }.
#[global] Instance sz_bool : Sz bool := { sz b := if b then 1 else 0 }.
#[global] Instance sz_tree : Sz tree := { sz := tree_obs }.
#[global] Instance sz_list {A : Type} `{Sz A} : Sz (list A) :=
  { sz l := fold_left (fun a x => (a + sz x) mod 10007) l 0 }.
#[global] Instance sz_pair {A B : Type} `{Sz A} `{Sz B} : Sz (A * B) :=
  { sz p := (sz (fst p) * 3 + sz (snd p)) mod 10007 }.
Inductive ptree (A : Type) : Type := PLeaf : ptree A | PNode : ptree A -> A -> ptree A -> ptree A.
Arguments PLeaf {A}.
Arguments PNode {A} _ _ _.
Fixpoint pmap {A B : Type} (f : A -> B) (t : ptree A) : ptree B :=
  match t with PLeaf => PLeaf | PNode l x r => PNode (pmap f l) (f x) (pmap f r) end.
Fixpoint pfold {A B : Type} (f : B -> A -> B) (t : ptree A) (acc : B) : B :=
  match t with PLeaf => acc | PNode l x r => pfold f r (f (pfold f l acc) x) end.
Fixpoint psize {A : Type} (t : ptree A) : nat :=
  match t with PLeaf => 0 | PNode l _ r => S (psize l + psize r) end.
CoInductive stream : Type := SCons : nat -> stream -> stream.
CoFixpoint sconst (n : nat) : stream := SCons n (sconst n).
CoFixpoint sfrom (n : nat) : stream := SCons n (sfrom (S n)).
CoFixpoint smap (f : nat -> nat) (s : stream) : stream :=
  match s with SCons x r => SCons (f x) (smap f r) end.
Fixpoint stake (k : nat) (s : stream) : list nat :=
  match k with O => [] | S k' => match s with SCons x r => x :: stake k' r end end.
Definition shd (s : stream) : nat := match s with SCons x _ => x end.
Class Mon (A : Type) := { munit : A; mop : A -> A -> A }.
#[global] Instance mon_nat : Mon nat := { munit := 0; mop := Nat.add }.
#[global] Instance mon_bool : Mon bool := { munit := false; mop := orb }.
#[global] Instance mon_list {A : Type} : Mon (list A) := { munit := []; mop := @app A }.
#[global] Instance mon_pair {A B : Type} `{Mon A} `{Mon B} : Mon (A * B) :=
  { munit := (munit, munit); mop p q := (mop (fst p) (fst q), mop (snd p) (snd q)) }.
Definition mconcat {A : Type} `{Mon A} (l : list A) : A := fold_right mop munit l.
Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).
Definition sbind {A B : Type} (m : st A) (f : A -> st B) : st B := fun s => let (a, s') := m s in f a s'.
Definition sget : st nat := fun s => (s, s).
Definition sput (n : nat) : st unit := fun _ => (tt, Nat.modulo n 1000).
Record r3 : Type := mkr3 { ra : nat; rb : list nat; rc : bool }.
Definition stl (s : stream) : stream := match s with SCons _ r => r end.
Inductive rose : Type := RNode : nat -> list rose -> rose.
Fixpoint rose_obs (r : rose) : nat :=
  match r with RNode n ks => (n + fold_left (fun a k => (a * 3 + rose_obs k) mod 10007) ks 1) mod 10007 end.
Fixpoint rose_size (r : rose) : nat :=
  match r with RNode _ ks => S (fold_right (fun k a => rose_size k + a) 0 ks) end.
Fixpoint rose_map (f : nat -> nat) (r : rose) : rose :=
  match r with RNode n ks => RNode (f n) (map (rose_map f) ks) end.
Inductive mterm : Type := MLit : nat -> mterm | MAdd : mterm -> mlist -> mterm
with mlist : Type := MNil : mlist | MCons : mterm -> mlist -> mlist.
Fixpoint mt_obs (t : mterm) : nat :=
  match t with MLit n => n | MAdd a l => (mt_obs a * 5 + ml_obs l) mod 10007 end
with ml_obs (l : mlist) : nat :=
  match l with MNil => 1 | MCons t r => (mt_obs t * 3 + ml_obs r) mod 10007 end.
Record big7 : Type := mkbig7 { r7a : nat; r7b : bool; r7c : list nat; r7d : option nat; r7e : Z; r7f : pt; r7g : tree }.
Definition r7_obs (r : big7) : nat :=
  (r7a r + (if r7b r then 100 else 0) + fold_left Nat.add (r7c r) 0 * 3
   + (match r7d r with Some n => n * 7 + 1 | None => 0 end) + Z.to_nat (Z.abs (r7e r)) * 11
   + px (r7f r) * 13 + tree_obs (r7g r)) mod 10007.
Definition pick {A : Type} (b : bool) (x y : A) : A := if b then x else y.
Definition hd_or {A : Type} (d : A) (l : list A) : A := match l with [] => d | x :: _ => x end.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.

Notation T := nat.
Notation E0 R := (ST.Event R (fun _ : nat => T) +' exceptE Err).
(* a record holding only a proof: one value, nothing at run time *)
Record Wit : Type := mkWit { wit_ok : 0 = 0 }.
Definition eval_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 100000 (ST.run f)) with RetF v => v | _ => 0 end.
From Crane Require Import Mapping.Descriptor.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
#[global] Instance eval_st_mapping : OperationMapping (Ref eval_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)(Refs::BUILD_REFS)"%pstring;
     operation_contract := PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil) ReturnValue nil |}.
Definition obs_t (v : T) : nat := v mod 1000.
Definition obs_list (l : list T) : nat := fold_left (fun s v => (s * 7 + obs_t v) mod 1000) l 0.
Definition mk_arr {R : ST.Refs} (v : T) : itree (E0 R) (ST.array T) := ST.new_array 3 v.
Definition pick_arr {R : ST.Refs} (b : bool) (x y : ST.array T) : ST.array T := if b then x else y.
Definition st_1 {R : ST.Refs} : itree (E0 R) nat :=
  r0 <- ST.new_ref 0;;
  a0 <- ST.new_array 3 5;;
  let fix h5 (k6 : nat) (acc7 : nat) (p8 : ST.ref T) (q9 : ST.array T) : itree (E0 R) nat :=
    match k6 with
    | O => Ret ((acc7 * 9) mod 97)
    | S km10 =>
          let al11 := pick_arr (Nat.eqb (6 mod 3) (km10 mod 3)) q9 q9 in
          w12 <- h5 km10 km10 p8 q9;;
          ST.write_ref p8 w12;;
          Ret ((w12 + 7) mod 1000)
    end in
  y13 <- h5 4 9 r0 a0;;
  y14 <- h5 1 (y13 - 3) r0 a0;;
  let fix h15 (k16 : nat) (acc17 : nat) (p18 : ST.ref T) (q19 : ST.array T) : itree (E0 R) nat :=
    match k16 with
    | O => Ret y13
    | S km20 =>
          r21 <- ST.new_ref ((5 + ((y14 + 3) mod 1000)) mod 1000);;
          ST.write_ref r21 (y13 - (km20 - y14));;
          w22 <- h15 km20 (Nat.min ((6 * y14) mod 97) (y14 - 9)) p18 q19;;
          ST.write_ref p18 w22;;
          Ret ((w22 + (y14 - 9)) mod 1000)
    end in
  y23 <- h15 4 y13 r0 a0;;
  ST.write_ref r0 4;;
  ST.write_ref r0 ((y14 + (Nat.min y14 y14)) mod 1000);;
  let fix h24 (k25 : nat) (acc26 : nat) (p27 : ST.ref T) : itree (E0 R) nat :=
    match k25 with
    | O => Ret acc26
    | S km28 =>
          r29 <- ST.new_ref (((2 + y14) mod 1000) - ((5 * y13) mod 97));;
          let fix h30 (k31 : nat) (acc32 : nat) (p33 : ST.ref T) : itree (E0 R) nat :=
            match k31 with
            | O => Ret (Nat.min y23 6)
            | S km34 =>
                  let x35 := y14 in
                  let x36 := ((km28 * x35) mod 97) in
                  x37 <- ST.read_ref p33;;
                  x38 <- ST.read_ref p33;;
                  ST.write_ref p33 2;;
                  ST.write_ref p33 ((x38 + x38) mod 1000);;
                  h30 km34 ((acc32 + 5) mod 1000) p33
            end in
          y39 <- h30 5 9 p27;;
          y40 <- h30 0 ((y39 + y13) mod 1000) r29;;
          let x41 := y23 in
          w42 <- h24 km28 ((acc26 + ((0 * x41) mod 97)) mod 1000) p27;;
          ST.write_ref p27 w42;;
          Ret ((w42 + 1) mod 1000)
    end in
  h24 2 ((y23 + y23) mod 1000) r0.

Definition t_1 : nat := eval_st (fun R => @st_1 R).

End STRefLoopHelpersMismatch.

Crane Extraction "st_ref_loop_helpers_mismatch" STRefLoopHelpersMismatch.
