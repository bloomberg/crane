(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Randomness effects ([Mapping.Std.Random]): each operation. *)
From Corelib Require Import PrimInt63 PrimString PrimFloat PrimArray.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.Random.
Import ITreeNotations.
Local Open Scope itree_scope.
Set Crane Loopify.

Module RandomTest.

Definition seeded (seed : int) : itree randomE generator := new_generator seed.
Definition unseeded : itree randomE generator := system_generator.
Definition any (g : generator) : itree randomE int := random_int g.
Definition below (g : generator) (n : int) : itree randomE int := random_below g n.
Definition between (g : generator) (low high : int) : itree randomE int := random_between g low high.
Definition coin (g : generator) : itree randomE bool := random_bool g.
Definition chance (g : generator) (times out_of : int) : itree randomE bool := random_chance g times out_of.
Definition fraction (g : generator) : itree randomE float := random_float g.
Definition one_of (g : generator) (a : array int) : itree randomE (option int) := choose g a.
Definition shuffled (g : generator) (a : array int) : itree randomE (array int) := shuffle g a.
Definition secret : itree randomE int := system_int.
Definition secret_below (n : int) : itree randomE int := system_below n.
Definition token (n : int) : itree randomE string := system_bytes n.

(** Two dice: the example of [Effect/Random.v]. *)
Definition roll (g : generator) : itree randomE int :=
  a <- random_between g 1 6 ;;
  b <- random_between g 1 6 ;;
  Ret (PrimInt63.add a b).

End RandomTest.

Crane Extraction "random" RandomTest.
