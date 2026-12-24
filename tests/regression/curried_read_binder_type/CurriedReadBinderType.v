(** A curried function value read through nested binders ([twice], [pick],
    a local fixpoint folding function-valued accumulators over [st pt ->
    option nat]), with [suit] and [maybe] mapped to C++ types.  The plan and
    the lowering group the curried read's binders the same way; [t_4] is 0,
    as [vm_compute] gives.  Ephyra round 33. *)
From Crane Require Import Mapping.Std.NatInt.
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Descriptor.
From Crane Require Extraction.
From Stdlib Require Import List ZArith NArith Ascii Strings.String Sumbool Compare_dec.
Import ListNotations.
Local Open Scope nat_scope.
Infix "mod" := Nat.modulo (at level 40, no associativity).
Infix "/" := Nat.div.
Inductive suit : Type := Hearts | Spades | Clubs.
Inductive maybe (A : Type) : Type := Nothing | Just (x : A).
Arguments Nothing {A}.
Arguments Just {A} x.
Definition suit_next (s : suit) : suit := match s with Hearts => Spades | Spades => Clubs | Clubs => Hearts end.
Definition suit_code (s : suit) : nat := match s with Hearts => 1 | Spades => 2 | Clubs => 3 end.
Definition suit_of (n : nat) : suit := match Nat.modulo n 3 with 0 => Hearts | 1 => Spades | _ => Clubs end.
Definition mb_get {A : Type} (m : maybe A) (d : A) : A := match m with Nothing => d | Just x => x end.
Definition mb_map {A B : Type} (f : A -> B) (m : maybe A) : maybe B := match m with Nothing => Nothing | Just x => Just (f x) end.
Definition mb_of_opt {A : Type} (o : option A) : maybe A := match o with None => Nothing | Some x => Just x end.
Definition mb_to_list {A : Type} (m : maybe A) : list A := match m with Nothing => nil | Just x => cons x nil end.
Module TM.
Local Open Scope pstring_scope.
#[global] Instance suit_mapping : TypeMapping suit :=
  {| type_headers := ["cstdint"]; type_cpp := Crane.Cpp.Name "std::uint8_t"; type_components := [];
     type_copy := BitCopy; type_access := ReadOnlyValue ReadByValue; type_views := NoViews suit;
     type_interface := AlgebraicInterface
       [{| ctor_source := Ref Hearts; ctor_build := Expr "std::uint8_t{0}";
           ctor_view := Some {| view_requirement := PreferredObservation; case_test := "%scrut == 0"; case_fields := [] |} |};
        {| ctor_source := Ref Spades; ctor_build := Expr "std::uint8_t{1}";
           ctor_view := Some {| view_requirement := PreferredObservation; case_test := "%scrut == 1"; case_fields := [] |} |};
        {| ctor_source := Ref Clubs; ctor_build := Expr "std::uint8_t{2}";
           ctor_view := Some {| view_requirement := PreferredObservation; case_test := "%scrut == 2"; case_fields := [] |} |}];
     type_model := Structural; type_lifetime := NativeRAII; type_release := OrdinaryRelease; type_numerals := None |}.
#[global] Instance maybe_mapping (A : Type) : TypeMapping (maybe A) :=
  {| type_headers := ["optional"];
     type_cpp := Crane.Cpp.Apply "std::optional" [Crane.Cpp.TypeArg (Crane.Cpp.StoredComponent "element")];
     type_components := [{| component_name := "element"; component_type := FieldType (Ref (@Just A)) 0 |}];
     type_copy := CopyComponents ["element"]; type_access := ReadOnlyValue (ReadByComponents ["element"]);
     type_views := NoViews (maybe A);
     type_interface := AlgebraicInterface
       [{| ctor_source := Ref (@Nothing A); ctor_build := Expr "std::optional<%stored(element)>{}";
           ctor_view := Some {| view_requirement := CanonicalObservation; case_test := "!%scrut.has_value()"; case_fields := [] |} |};
        {| ctor_source := Ref (@Just A); ctor_build := Expr "std::optional<%stored(element)>{%a0}";
           ctor_view := Some {| view_requirement := CanonicalObservation; case_test := "%scrut.has_value()";
                                case_fields := [(0, CanonicalBorrowProjection "*%scrut")] |} |}];
     type_model := Structural; type_lifetime := NativeRAII; type_release := OrdinaryRelease; type_numerals := None |}.
#[global] Instance suit_next_mapping : OperationMapping (Ref suit_next) :=
  {| operation_headers := ["cstdint"];
     operation_cpp := Expr "static_cast<std::uint8_t>((%arg(s) + 1) % 3)";
     operation_contract := PureOperation [{| argument_name := "s"; argument_use := Read |}] ReturnValue [] |}.
#[global] Instance mb_get_mapping : OperationMapping (Ref (@mb_get)) :=
  {| operation_headers := ["optional"];
     operation_cpp := Expr "[](const auto& _m, auto _d) { return _m.has_value() ? *_m : _d; }(%arg(m), %arg(d))";
     operation_contract := PureOperation [{| argument_name := "m"; argument_use := Read |}; {| argument_name := "d"; argument_use := Read |}] ReturnValue [] |}.
End TM.
Import TM.

Module CurriedReadBinderType.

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

Definition t_4 : nat :=
  ((fun w190 : ((st pt) -> (option nat)) => ((fun w191 : (option nat) => match w191 with Some v => S ((fun w192 : nat => w192) v) | None => 0 end) (w190 (sret (mkpt 0 true))) + (fun w191 : (option nat) => match w191 with Some v => S ((fun w192 : nat => w192) v) | None => 0 end) (w190 (sret (mkpt 0 true)))) mod 10007) (twice (pick true (fun _ : ((st pt) -> (option nat)) => (fun _ : (st pt) => (@None nat))) (let fix go155 (l156 : (list suit)) (acc157 : (((st pt) -> (option nat)) -> ((st pt) -> (option nat)))) {struct l156} : (((st pt) -> (option nat)) -> ((st pt) -> (option nat))) := match l156 with [] => (fun _ : ((st pt) -> (option nat)) => (fun _ : (st pt) => (@None nat))) | e158 :: rest159 => (fold_left (fun (acc167 : (((st pt) -> (option nat)) -> ((st pt) -> (option nat)))) (e168 : nat) => acc167) [0%nat] (fun k169 : ((st pt) -> (option nat)) => (fun k170 : (st pt) => (@None nat)))) end in go155 (let x171 : pt := (mkpt 5%nat true) in [Hearts; Spades; Clubs; Spades]) (let cf := (fun y172 : (nat -> rose) => (fun k173 : (st pt) => (@None nat))) in let cg := (twice (fun k174 : (((st pt) -> (option nat)) -> (nat -> rose)) => (fun k175 : ((st pt) -> (option nat)) => (fun k176 : nat => (RNode 134%nat [])))) (fun k177 : ((st pt) -> (option nat)) => (fun k178 : nat => (RNode 7%nat [])))) in fun c179 : ((st pt) -> (option nat)) => cf (cg c179)))) (fun y180 : (st pt) => (let fix go181 (l182 : (list nat)) (acc183 : (option nat)) {struct l182} : (option nat) := match l182 with [] => acc183 | e184 :: rest185 => go181 rest185 (hd_error ((fun k186 : nat => (@nil nat)) e184)) end in go181 (nth_or (mb_to_list (Just (@nil nat))) 7%nat (match 4%nat with O => [12%nat; 11%nat; 10%nat] | S m187 => [3%nat; 6%nat] end)) (match (nth (9%nat mod 6) (stake 6 (sfrom 7%nat)) 0) with O => (let x189 := 12%nat in (Some 0%nat)) | S m188 => (@None nat) end))))).

End CurriedReadBinderType.

Crane Extraction "curried_read_binder_type" CurriedReadBinderType.
