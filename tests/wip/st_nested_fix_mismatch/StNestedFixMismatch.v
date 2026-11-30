(** Crane bug (Ephyra round 33, pre-existing, not minimised): an ST program
    of nested local fixpoints -- a non-tail one writing a reference, one
    whose branch holds another fixpoint and an [ST.for_each_with] -- run with
    [eval_st].  Expected: [t_2] is 176, as [vm_compute] gives.  Actual: the
    C++ computes 362. *)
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

Module StNestedFixMismatch.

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
Definition g1 {R : ST.Refs} (w : Wit) (p : ST.ref T) (q : ST.array T) (acc i : nat) : itree (E0 R) nat :=
  let x1 := (((6 - acc) + (9 - acc)) mod 1000) in
  ST.swap_array q ((x1 - 4) mod 3) (((3 * x1) mod 97) mod 3);;
  a2 <- ST.new_array 3 acc;;
  Ret ((((5 + x1) mod 1000) * acc) mod 97).

Definition st_2 {R : ST.Refs} : itree (E0 R) nat :=
  r0 <- ST.new_ref 9;;
  a0 <- ST.new_array 3 8;;
  let fix h25 (k26 : nat) (acc27 : nat) (p28 : ST.ref T) : itree (E0 R) nat :=
    match k26 with
    | O => Ret (acc27 - acc27)
    | S km29 =>
          ST.write_ref r0 km29;;
          r30 <- ST.new_ref acc27;;
          w31 <- h25 km29 km29 p28;;
          ST.write_ref r0 w31;;
          Ret ((w31 + ((4 * 5) mod 97)) mod 1000)
    end in
  y32 <- h25 4 1 r0;;
  let fix h33 (k34 : nat) (acc35 : nat) (q36 : ST.array T) : itree (E0 R) nat :=
    match k34 with
    | O => Ret ((2 + acc35) mod 1000)
    | S km37 =>
          ST.swap_array q36 ((Nat.min 7 acc35) mod 3) (((y32 * 1) mod 97) mod 3);;
          z38 <- (if (Nat.ltb (3 - 2) (7 - 2)) then
              let fix h39 (k40 : nat) (acc41 : nat) (p42 : ST.ref T) : itree (E0 R) nat :=
                match k40 with
                | O => Ret ((km37 * km37) mod 97)
                | S km43 =>
                      let x44 := ((((y32 + 8) mod 1000) * 6) mod 97) in
                      h39 km43 (Nat.min ((0 + 0) mod 1000) (Nat.min 7 km37)) p42
                end in
              y45 <- h39 2 (acc35 - 3) r0;;
              y46 <- h39 5 ((acc35 + y45) mod 1000) r0;;
              ST.write_ref r0 y32;;
              y47 <- ST.for_each_with (seq 0 0) ((3 * km37) mod 97) (g1 (mkWit eq_refl) r0 q36);;
              x48 <- ST.read_ref r0;;
              let fix h49 (k50 : nat) (acc51 : nat) (p52 : ST.ref T) : itree (E0 R) nat :=
                match k50 with
                | O => Ret ((8 + 7) mod 1000)
                | S km53 =>
                      r54 <- ST.new_ref ((6 + (acc35 - y46)) mod 1000);;
                      ST.write_ref r54 (((Nat.min 5 5) + ((1 + km37) mod 1000)) mod 1000);;
                      let x55 := 7 in
                      w56 <- h49 km53 (0 - ((y45 + x48) mod 1000)) p52;;
                      ST.write_ref p52 w56;;
                      Ret ((w56 + (x48 - 1)) mod 1000)
                end in
              h49 2 (Nat.min y32 0) r0
            else (if (Nat.ltb acc35 ((km37 + 6) mod 1000)) then
              y57 <- ST.for_each_with (seq 0 2) ((6 + km37) mod 1000) (g1 (mkWit eq_refl) r0 a0);;
              let fix h58 (k59 : nat) (acc60 : nat) (p61 : ST.ref T) : itree (E0 R) nat :=
                match k59 with
                | O => Ret ((acc35 + y57) mod 1000)
                | S km62 =>
                      y63 <- g1 (mkWit eq_refl) r0 a0 (Nat.min y57 acc35) (y32 - 2);;
                      ST.write_ref r0 (((km37 - 1) * (Nat.min acc60 y57)) mod 97);;
                      h58 km62 0 p61
                end in
              h58 5 (0 - y57) r0
            else
              y64 <- ST.for_each_with (seq 0 1) ((acc35 + km37) mod 1000) (g1 (mkWit eq_refl) r0 q36);;
              let fix h65 (k66 : nat) (acc67 : nat) (q68 : ST.array T) : itree (E0 R) nat :=
                match k66 with
                | O => Ret ((y64 + y64) mod 1000)
                | S km69 =>
                      let x70 := y32 in
                      ST.write_array q68 (km69 mod 3) ((y64 + ((7 * 3) mod 97)) mod 1000);;
                      h65 km69 (Nat.min ((2 * 7) mod 97) 3) q68
                end in
              y71 <- h65 4 8 a0;;
              ST.write_ref r0 y71;;
              let x72 := (1 - (Nat.min y71 y71)) in
              Ret (((acc35 - y32) + (3 - y71)) mod 1000)));;
          let fix h73 (k74 : nat) (acc75 : nat) (p76 : ST.ref T) : itree (E0 R) nat :=
            match k74 with
            | O => Ret (acc75 - acc75)
            | S km77 =>
                  let x78 := (((z38 + acc75) mod 1000) - ((0 * z38) mod 97)) in
                  h73 km77 x78 p76
            end in
          y79 <- h73 3 ((acc35 + acc35) mod 1000) r0;;
          w80 <- h33 km37 z38 q36;;
          Ret ((w80 + km37) mod 1000)
    end in
  y81 <- h33 2 y32 a0;;
  z82 <- (if (Nat.ltb (y32 - 6) (2 - y81)) then
      x83 <- ST.read_ref r0;;
      x84 <- ST.read_ref r0;;
      ST.write_ref r0 0;;
      ST.write_ref r0 ((x84 + x84) mod 1000);;
      x85 <- ST.read_ref r0;;
      x86 <- ST.read_ref r0;;
      ST.write_ref r0 ((x83 + 8) mod 1000);;
      ST.write_ref r0 ((x85 + x86) mod 1000);;
      Ret ((((x84 * x84) mod 97) + (0 - 2)) mod 1000)
    else (
      let fix h87 (k88 : nat) (acc89 : nat) (p90 : ST.ref T) : itree (E0 R) nat :=
        match k88 with
        | O => Ret ((acc89 * y81) mod 97)
        | S km91 =>
              r92 <- ST.new_ref km91;;
              x93 <- ST.read_ref p90;;
              x94 <- ST.read_ref r92;;
              ST.write_ref p90 ((x94 + km91) mod 1000);;
              ST.write_ref r92 ((x94 + x93) mod 1000);;
              w95 <- h87 km91 ((((1 * y81) mod 97) + x94) mod 1000) p90;;
              Ret ((w95 + x93) mod 1000)
        end in
      y96 <- h87 3 ((5 + y81) mod 1000) r0;;
      y97 <- h87 0 ((7 + 1) mod 1000) r0;;
      let fix h98 (k99 : nat) (acc100 : nat) (p101 : ST.ref T) (q102 : ST.array T) : itree (E0 R) nat :=
        match k99 with
        | O => Ret ((y32 * 6) mod 97)
        | S km103 =>
              let fix h104 (k105 : nat) (acc106 : nat) (p107 : ST.ref T) (q108 : ST.array T) : itree (E0 R) nat :=
                match k105 with
                | O => Ret km103
                | S km109 =>
                      ST.write_ref p107 ((acc100 + ((y97 + acc106) mod 1000)) mod 1000);;
                      w110 <- h104 km109 ((6 * 4) mod 97) p107 q108;;
                      ST.write_ref p107 w110;;
                      Ret ((w110 + (acc100 - 7)) mod 1000)
                end in
              y111 <- h104 5 y96 p101 q102;;
              y112 <- h104 5 ((6 + 1) mod 1000) r0 q102;;
              x113 <- ST.read_ref r0;;
              x114 <- ST.read_ref r0;;
              ST.write_ref r0 7;;
              ST.write_ref r0 ((x114 + x114) mod 1000);;
              ST.swap_array q102 ((8 - y32) mod 3) (((7 * 8) mod 97) mod 3);;
              h98 km103 ((km103 + (y81 - y96)) mod 1000) p101 q102
        end in
      y115 <- h98 5 y81 r0 a0;;
      Ret (((3 * y115) mod 97) - 8)));;
  Ret y81.

Definition t_2 : nat := eval_st (fun R => @st_2 R).

End StNestedFixMismatch.

Crane Extraction "st_nested_fix_mismatch" StNestedFixMismatch.
