(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Network effects ([Mapping.Std.Net]): each operation, and an echo server and
    client. *)
From Corelib Require Import PrimInt63 PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.Net.
Import ITreeNotations.
Local Open Scope itree_scope.
Set Crane Loopify.

Module NetTest.

Definition connecting (host : string) (port : int) : itree networkE (option connection) := connect host port.
Definition listening (host : string) (port : int) : itree networkE (option listener) := listen_on host port.
Definition port_of (l : listener) : itree networkE int := listening_port l.
Definition accepting (l : listener) : itree networkE (option connection) := accept l.
Definition stop (l : listener) : itree networkE unit := close_listener l.
Definition say (c : connection) (s : string) : itree networkE bool := send c s.
Definition hear (c : connection) (n : int) : itree networkE (option string) := receive c n.
Definition finish (c : connection) : itree networkE unit := finish_sending c.
Definition patience (c : connection) (ms : int) : itree networkE bool := set_timeout c ms.
Definition hang_up (c : connection) : itree networkE unit := close_connection c.
Definition hear_exactly (c : connection) (n : int) : itree networkE (option string) := receive_exactly c n.
Definition hear_all (c : connection) (limit : int) : itree networkE (option string) := receive_all c limit.

(** Send back all that comes, until the other side has finished: whether it
    all was. *)
Definition echo (c : connection) : itree networkE bool :=
  ITree.iter (fun _ : unit =>
    received <- receive c 4096 ;;
    match received with
    | None => Ret (inr false)
    | Some s =>
      if PrimInt63.eqb (PrimString.length s) 0 then finish_sending c ;; Ret (inr true)
      else
        sent <- send c s ;;
        Ret (if sent : bool then inl tt else inr false)
    end) tt.

(** Echo to the next [n] to connect, one after another: how many heard it
    all. *)
Fixpoint serve (n : nat) (l : listener) (served : nat) : itree networkE nat :=
  match n with
  | O => Ret served
  | S n =>
    accepted <- accept l ;;
    match accepted with
    | None => Ret served
    | Some c =>
      echoed <- echo c ;;
      close_connection c ;;
      serve n l (if echoed : bool then S served else served)
    end
  end.

(** Send a request, and answer with all that comes back: the example of
    [Effect/Net.v]. *)
Definition ask (host : string) (port : int) (request : string) : itree networkE (option string) :=
  connected <- connect host port ;;
  match connected with
  | None => Ret None
  | Some c =>
    send c request ;;
    finish_sending c ;;
    receive_all c 1000000
  end.

End NetTest.

Crane Extraction "net" NetTest.
