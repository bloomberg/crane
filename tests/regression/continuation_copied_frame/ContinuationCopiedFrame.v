(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Regression for native recursion under copied continuations. Before
    the fix, [run]'s recursive call is under
    three inlined continuations ([with_values], [with_outputs], [under]).
    With [Set Crane Loopify] only the copy of the call in [with_outputs]'s
    [else] branch becomes a step of the explicit stack; the copies in its
    [then] branch, whose result two nested [let r := k ...] read, stay
    native:
      r = converts(run(d_, s0, u));
      r0 = converts(run(d_, with_stack(s0, List<uint64_t>::cons(m_, old)), u));
    And each level is large: every inlined copy of the continuation has its
    own [client] and [outcome] locals and temporaries, by value, in the one
    frame of [run].  sizeof(client) is 832; a level takes 34,033 bytes at
    -O2 (58,140 at -O0), about 40 clients, and [t 246] crashes at -O2
    ([t 144] at -O0) with an 8 MB stack.
    The calls in the [then] branch should also be steps of the explicit
    stack. [t n] is 15.

    A model of qedb's [Cli/Driver.v] [run_client_at] (a CALL in a
    procedure's body, branch [ra258-s4]): six copies of the continuation,
    none on an explicit stack, 681,968 bytes a level at -O2 with a
    [client_state] of 43,392 bytes.  Written without continuations it is a
    loop (see [wide_frame_inline_stack] for what that then costs). *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Set Crane Loopify.
Module ContinuationCopiedFrame.
  (* A wide state, as an engine's is: 26 lists. *)
  Record client := { stack : list nat; vars : list nat; f0 : list nat; f1 : list nat; f2 : list nat; f3 : list nat; f4 : list nat; f5 : list nat; f6 : list nat; f7 : list nat; f8 : list nat; f9 : list nat; f10 : list nat; f11 : list nat; f12 : list nat; f13 : list nat; f14 : list nat; f15 : list nat; f16 : list nat; f17 : list nat; f18 : list nat; f19 : list nat; f20 : list nat; f21 : list nat; f22 : list nat; f23 : list nat }.
  Record outcome := { state : client; failed : bool }.

  Definition with_stack (s : client) (l : list nat) : client :=
    {| stack := l; vars := vars s; f0 := f0 s; f1 := f1 s; f2 := f2 s; f3 := f3 s; f4 := f4 s; f5 := f5 s; f6 := f6 s; f7 := f7 s; f8 := f8 s; f9 := f9 s; f10 := f10 s; f11 := f11 s; f12 := f12 s; f13 := f13 s; f14 := f14 s; f15 := f15 s; f16 := f16 s; f17 := f17 s; f18 := f18 s; f19 := f19 s; f20 := f20 s; f21 := f21 s; f22 := f22 s; f23 := f23 s |}.
  Definition with_vars (s : client) (l : list nat) : client :=
    {| stack := stack s; vars := l; f0 := f0 s; f1 := f1 s; f2 := f2 s; f3 := f3 s; f4 := f4 s; f5 := f5 s; f6 := f6 s; f7 := f7 s; f8 := f8 s; f9 := f9 s; f10 := f10 s; f11 := f11 s; f12 := f12 s; f13 := f13 s; f14 := f14 s; f15 := f15 s; f16 := f16 s; f17 := f17 s; f18 := f18 s; f19 := f19 s; f20 := f20 s; f21 := f21 s; f22 := f22 s; f23 := f23 s |}.

  Definition under (s : client) (o : option nat) (k : client -> outcome) : outcome :=
    match o with
    | None => k s
    | Some u =>
        let old := stack s in
        let r := k (with_stack s (u :: old)) in
        {| state := with_stack (state r) old; failed := failed r |}
    end.

  Definition with_values (s : client) (m : nat) (k : nat -> outcome) : outcome :=
    match vars s with
    | [] => {| state := s; failed := true |}
    | x :: _ => k (if Nat.eqb x 77 then x else m)
    end.

  Definition with_outputs (s : client) (m : nat) (k : client -> outcome) : outcome :=
    if Nat.ltb 88 m then
      let r := k (with_vars s (m :: vars s)) in
      {| state := with_vars (state r) (vars s); failed := failed r |}
    else k s.

  Definition converts (r : outcome) : outcome :=
    match vars (state r) with
    | [] => r
    | x :: tl => {| state := with_vars (state r) (x :: tl); failed := failed r |}
    end.

  Inductive call := Nested : nat -> list nat -> call | Plain.
  Definition call_of (s : client) (m : nat) : call :=
    match vars s with [] => Plain | _ :: tl => Nested (m + 1) tl end.
  Definition plain (s : client) (m : nat) : outcome := {| state := with_vars s [m]; failed := false |}.

  Fixpoint run (depth : nat) (s : client) (m : nat) : outcome :=
    with_values s m (fun m' => with_outputs s m' (fun s0 =>
      under s0 (if Nat.eqb m' 99 then None else Some m') (fun s1 =>
        match call_of s0 m' with
        | Nested u _ =>
            match depth with
            | O => plain s1 u
            | S d' => converts (run d' s1 u)
            end
        | Plain => plain s1 m'
        end))).

  Definition start : client :=
    {| stack := [1; 2; 3]; vars := [4; 5; 6]; f0 := []; f1 := []; f2 := []; f3 := []; f4 := []; f5 := []; f6 := []; f7 := []; f8 := []; f9 := []; f10 := []; f11 := []; f12 := []; f13 := []; f14 := []; f15 := []; f16 := []; f17 := []; f18 := []; f19 := []; f20 := []; f21 := []; f22 := []; f23 := [] |}.
  (* Each continuation restores the previous vars, so their sum is 15. *)
  Definition t (n : nat) : nat := fold_right Nat.add 0 (vars (state (run n start 100))).
End ContinuationCopiedFrame.
Crane Extraction "continuation_copied_frame" ContinuationCopiedFrame.
