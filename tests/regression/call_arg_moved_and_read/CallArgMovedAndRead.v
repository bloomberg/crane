(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug (fixed), wrong code: a variable passed by reference
    and also moved into another argument of the same call.  [under]'s
    continuation is inlined in [run], whose [Nested] arm was
      r = converts(s1, run(d_, std::move(s1), n));
    [converts] takes [s1] by const reference and reads it after the inner
    call has moved it away.  Loopify leaves this call native, in a match
    run where it stands, and saves no frame for it; the move was planned as
    if a frame had saved [s1].  Expected: [s1] copied into the inner call;
    [t] is 15.

    The pieces it takes: [run] recurses natively here (without the match
    on [call_of] it runs on Loopify's explicit stack, and is right), and
    its [s] is passed by value ([settle] returns its argument).

    qedb: [Cli/Driver.v] [run_client_at], [with_call_converts fuel now s1
    o2 (run_client_at d' u fuel now s1 o2)]; worked around by a rebuilt
    copy of [s1] made before the call ([client_copy]). *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Set Crane Loopify.
Module CallArgMovedAndRead.
  Record client := { stack : list nat; vars : list nat }.
  Record outcome := { state : client; failed : bool }.

  Definition with_stack (s : client) (l : list nat) : client := {| stack := l; vars := vars s |}.

  Definition under (s : client) (o : option nat) (k : client -> outcome) : outcome :=
    match o with
    | None => k s
    | Some u =>
        let r := k (with_stack s (u :: stack s)) in
        {| state := with_stack (state r) (stack s); failed := failed r |}
    end.

  (* On a failure the client before the call, [s], is put back. *)
  Definition converts (s : client) (r : outcome) : outcome :=
    match vars (state r) with
    | [] => r
    | x :: _ => if Nat.eqb x 4 then {| state := s; failed := true |} else r
    end.

  (* Returned as it is, [s] is passed by value. *)
  Definition settle (b : bool) (s : client) : client := if b then s else {| stack := []; vars := [] |}.

  Definition keep (s : client) (b : bool) : outcome := {| state := settle true s; failed := b |}.

  Inductive call := Nested : nat -> list nat -> call | Plain.

  Definition call_of (s : client) (m : nat) : call :=
    match vars s with [] => Plain | _ :: tl => Nested (m + 1) tl end.

  Fixpoint run (depth : nat) (s : client) (m : nat) : outcome :=
    under s (if Nat.eqb m 9 then None else Some m) (fun s1 =>
      match call_of s m with
      | Nested n _ =>
          match depth with
          | O => keep s1 false
          | S d' => converts s1 (run d' s1 n)
          end
      | Plain => keep s1 true
      end).

  (* The client before the call is put back: 4 + 5 + 6 = 15. *)
  Definition t : nat := fold_right Nat.add 0 (vars (state (run 2 {| stack := [1; 2; 3]; vars := [4; 5; 6] |} 8))).
End CallArgMovedAndRead.
Crane Extraction "call_arg_moved_and_read" CallArgMovedAndRead.
