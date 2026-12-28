(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug (fixed), native stack: under [Set Crane Loopify] a local
    fixpoint over a list whose steps are sequenced by a [bind] stayed native
    recursion, and the stack grew with the list: [local n] crashed
    (segmentation fault, 8 MB stack) at n = 5742 at -O0 and n = 7468 at -O2.
    Two causes.  The binds of a loopified function are unfolded where that
    takes a recursive call out of a continuation, but the calls a local
    fixpoint makes of itself did not count as such, so [pairs] called itself
    inside the closure given to [bind].  And [walk] is a method, in whose
    body only local tail loops were lowered, no local machine.
    [top] is the same recursion with the list walked by a top-level fixpoint
    [tpairs], and [flat] a local fixpoint in a function that does not
    recurse.  Expected: each runs on an explicit stack; [local], [top] and
    [flat] of 100000 are 100000.

    qedb: [Typed/Resolve.v] [regroup] ([all], [pairs]; about 20 KB a WHEN,
    410 crash). *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Set Crane Loopify.
Module LocalFixListNative.
  Inductive res (A : Type) := Ok (a : A) | Err (n : nat).
  Arguments Ok {A} a. Arguments Err {A} n.
  Definition bind {A B} (m : res A) (f : A -> res B) : res B :=
    match m with Ok a => f a | Err n => Err n end.
  Notation "' p <- m ;; k" := (bind m (fun p => k)) (at level 61, p pattern, m at next level, right associativity).

  Inductive expr :=
    Lit : nat -> expr | Neg : expr -> expr | Case : list (expr * expr) -> expr.

  (* The arms by a local fixpoint. *)
  Fixpoint walk (cs : list nat) (e : expr) {struct e} : res (expr * list nat) :=
    let fix pairs (cs0 : list nat) (ws : list (expr * expr)) : res (list (expr * expr) * list nat) :=
      match ws with
      | [] => Ok ([], cs0)
      | (w, r) :: tl =>
          '(w1, cs1) <- walk cs0 w ;; '(r1, cs2) <- walk cs1 r ;;
          '(tl1, cs3) <- pairs cs2 tl ;; Ok ((w1, r1) :: tl1, cs3)
      end in
    match e with
    | Lit n => Ok (Lit (n + 1), cs)
    | Neg a => '(a1, cs1) <- walk cs a ;; Ok (Neg a1, cs1)
    | Case ws => '(ws1, cs1) <- pairs cs ws ;; Ok (Case ws1, cs1)
    end.

  (* The same recursion, the arms by a top-level fixpoint. *)
  Fixpoint tpairs (f : list nat -> expr -> res (expr * list nat)) (cs0 : list nat) (ws : list (expr * expr))
    : res (list (expr * expr) * list nat) :=
    match ws with
    | [] => Ok ([], cs0)
    | (w, r) :: tl =>
        '(w1, cs1) <- f cs0 w ;; '(r1, cs2) <- f cs1 r ;;
        '(tl1, cs3) <- tpairs f cs2 tl ;; Ok ((w1, r1) :: tl1, cs3)
    end.

  Fixpoint twalk (cs : list nat) (e : expr) {struct e} : res (expr * list nat) :=
    match e with
    | Lit n => Ok (Lit (n + 1), cs)
    | Neg a => '(a1, cs1) <- twalk cs a ;; Ok (Neg a1, cs1)
    | Case ws => '(ws1, cs1) <- tpairs twalk cs ws ;; Ok (Case ws1, cs1)
    end.

  Fixpoint arms (n : nat) (acc : list (expr * expr)) : list (expr * expr) :=
    match n with O => acc | S m => arms m ((Lit 1, Neg (Lit 2)) :: acc) end.

  Definition count (r : res (expr * list nat)) : nat :=
    match r with Ok (Case ws, _) => fold_left (fun a _ => a + 1) ws 0 | _ => 0 end.

  (* Both are [n]. *)
  Definition local (n : nat) : nat := count (walk [] (Case (arms n []))).
  Definition top (n : nat) : nat := count (twalk [] (Case (arms n []))).

  Definition step (x : nat) : res nat := if Nat.eqb x 7 then Err x else Ok (x + 1).
  Definition flat (n : nat) : nat :=
    let fix go (l : list nat) : res (list nat) :=
      match l with
      | [] => Ok []
      | x :: tl => 'y <- step x ;; 'r <- go tl ;; Ok (y :: r)
      end in
    match go (repeat 1 n) with Ok l => length l | Err _ => 0 end.
End LocalFixListNative.
Crane Extraction "local_fix_list_native" LocalFixListNative.
