(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A rank-3 parameter, [k : (forall X, list X -> list X) -> nat], given
    a function that applies its argument partially ([map (h (list nat))]),
    passed a polymorphic constant [@nt4] and one declared at an alias.
    The box [k] is applied to is opened into a generic lambda that [map]'s
    [std::is_invocable_r_v] constraint asks about.  With its return type
    deduced, the satisfaction check instantiates its body, and clang (Apple
    21 and Homebrew 22.1.3) then emits the vtable of
    [__shared_ptr_emplace<List<crane::obj>>] without its virtual members:
    the program did not link.  Valid C++; reduced:
{[
template <class T> struct Box { virtual void f() {} };
template <class U> void g(U) { new Box<U>(); }
template <class F> requires requires(F f) { f(0); }
void map(F f) { f(0); }
int main() {
  auto h = [](auto a) -> int { g(a); return 0; };
  map([=](auto x) { return h(x); });   // undefined Box<int>::f()
}
]}
    Writing [-> int] on the outer lambda links.  Crane now states the
    generic lambda's return type, the quantifier body's result.  Found by
    Ephyra round 32 (FZ_RANK2). *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank3BoxLinkVtable.
  Definition ntr (F G : Type -> Type) : Type := forall X, F X -> G X.
  Definition ob_list {A : Type} (f : A -> nat) (l : list A) : nat := fold_left (fun a x => a * 3 + f x + 1) l 1.
  Definition nt4 {X : Type} (a : list X) : list X := a ++ a.
  Definition nt5 : ntr list list := fun X a => tl a.
  Definition use (h : forall X, list X -> list X) : nat :=
    ob_list (ob_list (fun l => fold_left Nat.add l 0)) (map (h (list nat)) [[[8; 2]]; []]) + ob_list (fun n => n) (h nat [1; 2]).
  Definition rank3 (k : (forall X, list X -> list X) -> nat) : nat := k (@nt4) * 7 + k nt5.
  Definition t_1 : nat := rank3 use.
End Rank3BoxLinkVtable.

Crane Extraction "rank3_box_link_vtable" Rank3BoxLinkVtable.
