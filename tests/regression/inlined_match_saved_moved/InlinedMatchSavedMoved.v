(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug (fixed), wrong code: a local moved in one branch of
    an inlined match and read after the match.  [under] saves the stack
    [old], runs its continuation and puts [old] back.  Its continuation,
    inlined in [run], matches on [p], and the branch that recurses was
      r = run(d_, with_stack(st, List<uint64_t>::cons(u, std::move(old))), m);
    after which both branches read [old]:
      _tmp1 = outcome{with_stack(r.state, old), r.lines};
    The outer stack was then a moved-from list.  Loopify leaves this call
    native and saves no frame for it; the move was planned as if a frame
    had saved [old].  Expected: [old] copied there, as the [depth = 0]
    branch does; [t] is 6.

    The pieces it takes: the match on [p] inside [under]'s continuation
    with a catch-all branch that uses [p] whole, [also] around it (without
    it [run] runs on Loopify's explicit stack, and is right), and [st]
    passed by value ([settle] returns its argument).

    qedb: [Cli/Driver.v] [run_call_at]; worked around by an [under] in
    each branch of the match instead of the match inside one [under]. *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Set Crane Loopify.
Module InlinedMatchSavedMoved.
  Record auth := { owner : nat; stack : list nat }.
  Record engine := { rows : list nat; cat : auth }.
  Record outcome := { state : engine; lines : list nat }.
  Inductive stmt := SCall : nat -> list nat -> stmt | SOther : nat -> stmt | SNone.

  Definition with_stack (st : engine) (s : list nat) : engine :=
    {| rows := rows st; cat := {| owner := owner (cat st); stack := s |} |}.

  Definition under (st : engine) (o : option nat) (k : engine -> outcome) : outcome :=
    match o with
    | None => k st
    | Some u =>
        let old := stack (cat st) in
        let r := k (with_stack st (u :: old)) in
        {| state := with_stack (state r) old; lines := lines r |}
    end.

  Definition definer (st : engine) (n : nat) : option nat :=
    if Nat.eqb n (owner (cat st)) then None else Some (n + 100).

  Definition body (n : nat) (st : engine) : stmt :=
    match rows st with
    | x :: _ => if Nat.ltb x n then SOther n else SCall (n + 1) (rows st)
    | [] => SNone
    end.

  (* Returned as it is, [st] is passed by value. *)
  Definition settle (b : bool) (st : engine) : engine := if b then st else {| rows := []; cat := cat st |}.

  Definition other (st : engine) (n : nat) : outcome := {| state := settle true st; lines := [n] |}.

  Definition also (ks : list nat) (r : outcome) : outcome :=
    match ks with
    | [] => r
    | _ :: _ => {| state := state r; lines := ks ++ lines r |}
    end.

  Definition simple (st : engine) (p : stmt) : outcome :=
    match p with SOther m => other st m | _ => other st 0 end.

  Fixpoint run (depth : nat) (st : engine) (n : nat) : outcome :=
    match body n st with
    | SNone => other st 0
    | p =>
      let d := definer st n in
      also (rows st) (under st d (fun st1 =>
        match p with
        | SCall m _ =>
            match depth with
            | O => other st1 7
            | S d' => run d' st1 m
            end
        | _ => simple st1 p
        end))
    end.

  (* The stack is put back: 1 + 2 + 3 = 6. *)
  Definition t : nat :=
    fold_right Nat.add 0 (stack (cat (state (run 5 {| rows := [2; 5]; cat := {| owner := 50; stack := [1; 2; 3] |} |} 1)))).
End InlinedMatchSavedMoved.
Crane Extraction "inlined_match_saved_moved" InlinedMatchSavedMoved.
