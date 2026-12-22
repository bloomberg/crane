(** A large parameter that a mutual fixpoint only passes along is taken
    by value, and copied at every call that is not its last use, as soon
    as a local [fix] in the block captures it.

    [walk] and [walk_forest] never consume [env]: they read [f0] and pass
    [env] to recursive calls, a [flat_map] closure and the local [go].
    Without [go] (FCons t tl => walk w env t ++ walk_forest w env tl),
    both take [const big &env]. With [go], both take [big env], so each
    recursive call in a branch copies the whole record into its own
    temporary, and clang keeps one stack slot per copy. Here [big] is
    about 4 KB and [walk]'s frame is 11488 bytes at -O2 (clang 22).

    Found in qedb: Sql/ColumnRefs.v [expr_columns] took the 11 KB
    catalog by value (its block has two local fixes in [query_columns_in])
    and made 70 copies, a 815 KB frame, so a WHERE of 14 conjuncts
    overflowed an 8 MB stack. qedb now passes two small fields instead.

    Expected: [env] by const reference in both functions.
    Actual: by value. Checked with the Crane installed in the
    crane-rocq93-flambda switch (qedb's CRANE_COMMIT); not built here. *)

From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Record big := {
  f0 : list nat;
  f1 : list nat;
  f2 : list nat;
  f3 : list nat;
  f4 : list nat;
  f5 : list nat;
  f6 : list nat;
  f7 : list nat;
  f8 : list nat;
  f9 : list nat;
  f10 : list nat;
  f11 : list nat;
  f12 : list nat;
  f13 : list nat;
  f14 : list nat;
  f15 : list nat;
  f16 : list nat;
  f17 : list nat;
  f18 : list nat;
  f19 : list nat;
  f20 : list nat;
  f21 : list nat;
  f22 : list nat;
  f23 : list nat;
  f24 : list nat;
  f25 : list nat;
  f26 : list nat;
  f27 : list nat;
  f28 : list nat;
  f29 : list nat;
  f30 : list nat;
  f31 : list nat;
  f32 : list nat;
  f33 : list nat;
  f34 : list nat;
  f35 : list nat;
  f36 : list nat;
  f37 : list nat;
  f38 : list nat;
  f39 : list nat;
  f40 : list nat;
  f41 : list nat;
  f42 : list nat;
  f43 : list nat;
  f44 : list nat;
  f45 : list nat;
  f46 : list nat;
  f47 : list nat;
  f48 : list nat;
  f49 : list nat;
  f50 : list nat;
  f51 : list nat;
  f52 : list nat;
  f53 : list nat;
  f54 : list nat;
  f55 : list nat;
  f56 : list nat;
  f57 : list nat;
  f58 : list nat;
  f59 : list nat;
  f60 : list nat;
  f61 : list nat;
  f62 : list nat;
  f63 : list nat;
  f64 : list nat;
  f65 : list nat;
  f66 : list nat;
  f67 : list nat;
  f68 : list nat;
  f69 : list nat;
  f70 : list nat;
  f71 : list nat;
  f72 : list nat;
  f73 : list nat;
  f74 : list nat;
  f75 : list nat;
  f76 : list nat;
  f77 : list nat;
  f78 : list nat;
  f79 : list nat;
  f80 : list nat;
  f81 : list nat;
  f82 : list nat;
  f83 : list nat;
  f84 : list nat;
  f85 : list nat;
  f86 : list nat;
  f87 : list nat;
  f88 : list nat;
  f89 : list nat;
  f90 : list nat;
  f91 : list nat;
  f92 : list nat;
  f93 : list nat;
  f94 : list nat;
  f95 : list nat;
  f96 : list nat;
  f97 : list nat;
  f98 : list nat;
  f99 : list nat;
  f100 : list nat;
  f101 : list nat;
  f102 : list nat;
  f103 : list nat;
  f104 : list nat;
  f105 : list nat;
  f106 : list nat;
  f107 : list nat;
  f108 : list nat;
  f109 : list nat;
  f110 : list nat;
  f111 : list nat;
  f112 : list nat;
  f113 : list nat;
  f114 : list nat;
  f115 : list nat;
  f116 : list nat;
  f117 : list nat;
  f118 : list nat;
  f119 : list nat;
  f120 : list nat;
  f121 : list nat;
  f122 : list nat;
  f123 : list nat;
  f124 : list nat;
  f125 : list nat;
  f126 : list nat;
  f127 : list nat;
}.

Inductive tree :=
| Leaf : tree
| N2 : tree -> tree -> tree
| N3 : tree -> tree -> tree -> tree
| NL : list tree -> tree
| NF : forest -> tree
with forest :=
| FNil : forest
| FCons : tree -> forest -> forest.

Fixpoint walk (w : list nat) (env : big) (x : tree) {struct x} : list nat :=
  match x with
  | Leaf => f0 env
  | N2 a b => let ca := walk w env a in let cb := walk w env b in ca ++ cb
  | N3 a b c => let ca := walk w env a in let cb := walk w env b in let cc := walk w env c in ca ++ cb ++ cc
  | NL ts => flat_map (walk w env) ts
  | NF f => walk_forest w env f
  end
with walk_forest (w : list nat) (env : big) (f : forest) {struct f} : list nat :=
  match f with
  | FNil => w
  | FCons t tl =>
      let go := (fix go (acc : list nat) (ts : list tree) : list nat :=
                   match ts with [] => acc | u :: us => go (walk acc env u) us end) w [t] in
      go ++ walk_forest w env tl
  end.

Definition mk : big := {| f0 := [1]; f1 := []; f2 := []; f3 := []; f4 := []; f5 := []; f6 := []; f7 := []; f8 := []; f9 := []; f10 := []; f11 := []; f12 := []; f13 := []; f14 := []; f15 := []; f16 := []; f17 := []; f18 := []; f19 := []; f20 := []; f21 := []; f22 := []; f23 := []; f24 := []; f25 := []; f26 := []; f27 := []; f28 := []; f29 := []; f30 := []; f31 := []; f32 := []; f33 := []; f34 := []; f35 := []; f36 := []; f37 := []; f38 := []; f39 := []; f40 := []; f41 := []; f42 := []; f43 := []; f44 := []; f45 := []; f46 := []; f47 := []; f48 := []; f49 := []; f50 := []; f51 := []; f52 := []; f53 := []; f54 := []; f55 := []; f56 := []; f57 := []; f58 := []; f59 := []; f60 := []; f61 := []; f62 := []; f63 := []; f64 := []; f65 := []; f66 := []; f67 := []; f68 := []; f69 := []; f70 := []; f71 := []; f72 := []; f73 := []; f74 := []; f75 := []; f76 := []; f77 := []; f78 := []; f79 := []; f80 := []; f81 := []; f82 := []; f83 := []; f84 := []; f85 := []; f86 := []; f87 := []; f88 := []; f89 := []; f90 := []; f91 := []; f92 := []; f93 := []; f94 := []; f95 := []; f96 := []; f97 := []; f98 := []; f99 := []; f100 := []; f101 := []; f102 := []; f103 := []; f104 := []; f105 := []; f106 := []; f107 := []; f108 := []; f109 := []; f110 := []; f111 := []; f112 := []; f113 := []; f114 := []; f115 := []; f116 := []; f117 := []; f118 := []; f119 := []; f120 := []; f121 := []; f122 := []; f123 := []; f124 := []; f125 := []; f126 := []; f127 := [] |}.

Fixpoint chain (n : nat) : tree :=
  match n with O => Leaf | S k => N2 (chain k) Leaf end.

Definition count (n : nat) : nat := length (walk [] mk (chain n)).

Crane Extraction "big_param_by_value" count.
