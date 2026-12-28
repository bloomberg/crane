(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug (at 89848965f): under [Set Crane Loopify], a mutual fixpoint
    in a section (lowered to [_impl] lambdas over [_self_] arguments) whose
    members return pairs of different types.  In [lc], [snd (ec n) ++ match
    o with Some e => snd (ec e) | None => [] end] hoists [ec n] into a
    temporary declared with the result type of the block's last member
    [fc], not [ec]'s:
      std::pair<List<bool>, List<uint64_t>> _tmp4 =
          _self_ec0(_self_ec0, _self_lc0, _self_fc0, *n);
    "error: no viable conversion from 'pair<std::optional<bool>, [...]>' to
    'pair<List<bool>, [...]>'".  With CRANE_CHECK_IR=1 extraction stops
    first: "Crane IR check (typed fit): a value of type prod<list bool,
    list nat> put in a slot of type prod<option bool, list nat> (destination,
    unrelated) in ... ec".  (Moving [lc] last declares the temporary
    [List<uint64_t>], [lc]'s type.)  Expected: the temporary has [ec]'s type
    [std::pair<std::optional<bool>, List<uint64_t>>]; compiles; [t] is 23.
    Binding by a pattern, [let (_, cn) := ec n in cn ++ ...], gives
    [auto [_, cn] = ...] and compiles (the IR check still fails).  qedb
    works around it in theories/Sql/BackCasts.v [limit_casts] (commit
    1abe7a30). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Set Crane Loopify.
Module MutualSndTempType.
  Inductive expr : Type := ELit : nat -> expr | ESub : from -> expr
  with limit : Type := Limit : expr -> option expr -> limit
  with from : Type := FTable : nat -> from | FLimit : limit -> from.

  Section Walk.
  Variable k : nat.
  Fixpoint ec (e : expr) : option bool * list nat :=
    match e with ELit n => (None, [n + k]) | ESub f => (Some true, snd (fc f)) end
  with lc (l : limit) : list nat :=
    match l with
    | Limit n o => snd (ec n) ++ match o with Some e => snd (ec e) | None => [] end
    end
  with fc (f : from) : list bool * list nat :=
    match f with FTable n => ([true], [n]) | FLimit l => ([], lc l) end.
  End Walk.

  (* lc gives [11; 12]. *)
  Definition t : nat := fold_right Nat.add 0 (lc 10 (Limit (ELit 1) (Some (ELit 2)))).
End MutualSndTempType.
Crane Extraction "mutual_snd_temp_type" MutualSndTempType.
