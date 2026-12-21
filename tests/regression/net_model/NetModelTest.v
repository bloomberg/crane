(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The model of a network ([Monads.NetModel]) against the C++ that performs
    the same operations: scripts of pseudo-random operations, whose answers the
    model computes here, are run again on real sockets by the extracted
    program, which compares what each answers.  And programs proved correct in
    the model. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia.
From Crane Require Import Mapping.Std Mapping.NatInt Monads.ITree Monads.Net.
From Crane Require Import Monads.NetModel Monads.NetSpec.
From Crane Require Monads.FileDefs Monads.FileModel.
Import ListNotations ITreeNotations.
Local Abbreviation length := List.length.
Local Open Scope itree_scope.
Set Crane Loopify.

Module NetModelTest.

(** What an operation answers. *)
Inductive answer : Set :=
| Did (b : bool)
| Got (s : option string).

Definition same (a b : answer) : bool :=
  match a, b with
  | Did x, Did y => Bool.eqb x y
  | Got (Some x), Got (Some y) => match PrimString.compare x y with Eq => true | _ => false end
  | Got None, Got None => true
  | _, _ => false
  end.

(** Operations on the listeners and connections had so far, by number. *)
Inductive op : Set :=
| Listen_ | Connect_ (l : nat) | Accept_ (l : nat) | Stop (l : nat)
| Say (c : nat) (s : string) | Hear (c : nat) (n : int) | HearExactly (c : nat) (n : int)
| HearAll (c : nat) (limit : int) | Finish (c : nat) | Limit (c : nat) (ms : int) | HangUp (c : nat).

Record handles : Set := { ls : list listener; cs : list connection }.
Definition none : handles := {| ls := []; cs := [] |}.

Definition with_listener (h : handles) (o : option listener) : handles * answer :=
  match o with
  | Some l => ({| ls := ls h ++ [l]; cs := cs h |}, Did true)
  | None => (h, Did false)
  end.
Definition with_connection (h : handles) (o : option connection) : handles * answer :=
  match o with
  | Some c => ({| ls := ls h; cs := cs h ++ [c] |}, Did true)
  | None => (h, Did false)
  end.

Definition on_listener (h : handles) (l : nat) (f : listener -> itree networkE (handles * answer))
  : itree networkE (handles * answer) :=
  match nth_error (ls h) l with Some l => f l | None => Ret (h, Did false) end.
Definition on_connection (h : handles) (c : nat) (f : connection -> itree networkE answer)
  : itree networkE (handles * answer) :=
  match nth_error (cs h) c with
  | Some c => a <- f c ;; Ret (h, a)
  | None => Ret (h, Did false)
  end.

Definition do_op (h : handles) (o : op) : itree networkE (handles * answer) :=
  match o with
  | Listen_ => l <- listen_on "127.0.0.1" 0 ;; Ret (with_listener h l)
  | Connect_ l => on_listener h l (fun l =>
      port <- listening_port l ;; c <- connect "127.0.0.1" port ;; Ret (with_connection h c))
  | Accept_ l => on_listener h l (fun l => c <- accept l ;; Ret (with_connection h c))
  | Stop l => on_listener h l (fun l => close_listener l ;; Ret (h, Did true))
  | Say c s => on_connection h c (fun c => b <- send c s ;; Ret (Did b))
  | Hear c n => on_connection h c (fun c => s <- receive c n ;; Ret (Got s))
  | HearExactly c n => on_connection h c (fun c => s <- receive_exactly c n ;; Ret (Got s))
  | HearAll c limit => on_connection h c (fun c => s <- receive_all c limit ;; Ret (Got s))
  | Finish c => on_connection h c (fun c => finish_sending c ;; Ret (Did true))
  | Limit c ms => on_connection h c (fun c => b <- set_timeout c ms ;; Ret (Did b))
  | HangUp c => on_connection h c (fun c => close_connection c ;; Ret (Did true))
  end.

(** * Scripts *)

Definition random (seed : int) : int :=
  PrimInt63.lsr (PrimInt63.add (PrimInt63.mul seed 6364136223846793005) 1442695040888963407) 1.
Definition below (n : nat) (seed : int) : nat := nat_of (PrimInt63.mod (PrimInt63.lsr seed 20) (int_of n)).

(** One of the handles had last, mostly. *)
Definition one_of (n : nat) (seed : int) : nat := n - 1 - below (Nat.min (S n) 5) seed.

Definition some_op (h : handles) (r : int) : op :=
  let r1 := random r in
  let r2 := random r1 in
  let r3 := random r2 in
  let l := one_of (length (ls h)) r1 in
  let c := one_of (length (cs h)) r1 in
  let n := int_of (below 5 r2) in
  let s := nth (below 5 r2) [""; "a"; "bcd"; "efghij"; PrimString.make 300%uint63 122%uint63]%pstring ""%pstring in
  let which := match ls h, cs h with
               | [], _ => 0
               | _, [] => 1
               | _, [_] => 3
               | _, _ => below 32 r
               end in
  match which with
  | 0 => Listen_
  | 1 | 2 => Connect_ l
  | 3 | 4 | 5 => Accept_ l
  | 6 => if Nat.eqb (below 3 r3) 0 then Stop l else Listen_
  | 7 | 8 | 9 | 10 | 11 | 12 | 13 => Say c s
  | 14 | 15 | 16 | 17 => Hear c n
  | 18 | 19 | 20 | 21 | 22 | 23 => HearExactly c n
  | 24 | 25 | 26 => HearAll c (if Nat.eqb (below 3 r3) 0 then 4%uint63 else 5000%uint63)
  | 27 | 28 => Finish c
  | 29 | 30 => Limit c (if Nat.eqb (below 3 r3) 0 then 0%uint63 else 30%uint63)
  | _ => if Nat.eqb (below 2 r3) 0 then HangUp c else Say c s
  end.

(** Lucks as unlike as can be.  A real network has its own, so a script keeps
    only the operations that answer the same with all of them: and none that
    waits forever. *)
Definition lucks : list (nat -> nat) :=
  (* striking always or never, with pieces of a byte or of all there is *)
  let each strike piece n := if Nat.even n then strike else piece in
  [each 0 0; each 0 1000; each 1 0; each 1 1000; fun n => n; fun n => Nat.div n 2; fun n => Nat.div n 3].

Definition step_all (o : op) (l : list (world * handles)) : option (list (world * handles) * answer) :=
  let all := map (fun wh => exec 2000 (do_op (snd wh) o) (fst wh)) l in
  match all with
  | Some (_, (_, a)) :: _ =>
    if forallb (fun r => match r with Some (_, (_, b)) => same a b | None => false end) all
    then Some (flat_map (fun r => match r with Some (w, (h, _)) => [(w, h)] | None => [] end) all, a)
    else None
  | _ => None
  end.

Fixpoint script (n : nat) (seed : int) (l : list (world * handles)) : list (op * answer) :=
  match n, l with
  | S n, (_, h) :: _ =>
    let o := some_op h seed in
    let seed := random (random (random (random (random seed)))) in
    match step_all o l with
    | Some (l, a) => (o, a) :: script n seed l
    | None => script n seed l
    end
  | _, _ => []
  end.

Definition a_script (seed : int) : list (op * answer) :=
  script 120 (random seed) (map (fun luck => (empty_world luck, none)) lucks).

Definition scripts : list (list (op * answer)) :=
  Eval vm_compute in map (fun i => a_script (int_of i)) (seq 1 24).

(** The number of the first operation that answers otherwise than the model,
    if one does. *)
Fixpoint replay_from (l : list (op * answer)) (h : handles) (n : nat) : itree networkE (option nat) :=
  match l with
  | [] => Ret None
  | (o, a) :: l =>
    '(h, b) <- do_op h o ;;
    if same a b then replay_from l h (S n) else Ret (Some n)
  end.
Definition replay (i : nat) : itree networkE (option nat) := replay_from (nth i scripts []) none 0.
Definition script_count : nat := length scripts.

(** * Programs proved correct *)

(** Send a request, and answer with all that comes back. *)
Definition ask (host : string) (port : int) (request : string) : itree networkE (option string) :=
  connected <- connect host port ;;
  match connected with
  | None => Ret None
  | Some c =>
    send c request ;;
    finish_sending c ;;
    receive_all c 1000000
  end.

(** Someone who says back what they hear. *)
Definition echoing : peer := fun heard all => (heard, if all : bool then Finished else Speaking).

(** One who asks an echoing server is answered with the request, however it is
    divided on its way. *)
Theorem ask_echo host port request w :
  PrimInt63.eqb port 0 = false -> PrimInt63.ltb 65535 port = false ->
  reached host port (listeners w) = None -> servers w host port = Some echoing ->
  to_list request <> [] -> (Z.of_nat (length (to_list request)) <= 1000000)%Z ->
  spec (ask host port request) w (fun _ answer => answer = Some request).
Proof.
  intros H0 Hport Hown Hserver Hrequest Hlength. unfold ask.
  apply spec_bind, spec_perform. cbn. unfold connecting. rewrite H0, Hport, Hown, Hserver. cbn.
  set (s0 := fresh (Outside echoing)). set (n := length (sockets w)).
  assert (Hthere : forall (l : list socket) s, nth_error (l ++ [s]) (length l) = Some s)
    by (intros; rewrite nth_error_app2, Nat.sub_diag by apply le_n; reflexivity).
  apply spec_bind. apply (spec_send _ _ _ s0); [| reflexivity | reflexivity | exact Hrequest |].
  { split; [| split; [ reflexivity | discriminate ]]. cbn. unfold n. now rewrite Hthere. }
  apply spec_bind, spec_perform. cbn. unfold n. rewrite replace_last, Hthere. cbn. rewrite replace_last.
  set (s := with_finished (with_sent s0 (to_list request))).
  match goal with |- spec _ ?w' _ => set (w1 := w') end.
  assert (Hcoming : coming w1 s = to_list request) by reflexivity.
  eapply spec_weaken.
  2: { apply (receive_all_correct _ _ w1 s).
       - split; [| split; [ reflexivity | discriminate ]]. cbn. now rewrite Hthere.
       - rewrite Hcoming. apply to_list_valid.
       - reflexivity.
       - rewrite Hcoming. unfold nat_of. change (Uint63.to_Z 1000000) with 1000000%Z. unfold char63 in *. lia.
       - rewrite Hcoming. unfold nat_of. change (Uint63.to_Z PrimString.max_length) with 16777211%Z. unfold char63 in *. lia. }
  intros w' got (_ & b & -> & Hb). f_equal. apply to_list_inj. now rewrite Hb, Hcoming.
Qed.

End NetModelTest.

(** A program with files and connections runs in the two models side by
    side. *)
Module Both.
Import FileDefs.
Import (hints) FileModel.

Definition upload (path host : string) (port : int) : itree (fileHandleE +' networkE) (option string) :=
  file <- open_for_reading path ;;
  connected <- connect host port ;;
  match file, connected with
  | Some f, Some c =>
    s <- read_bytes f 100 ;;
    send c s ;;
    finish_sending c ;;
    receive_all c 1000
  | _, _ => Ret None
  end.

Definition a_file : FileModel.world := FileModel.put_file "a" (to_list "hello") FileModel.empty_world.
Definition an_echo : world :=
  {| servers := fun _ _ => Some NetModelTest.echoing; visitors := fun _ => []; free := fun _ _ => true;
     listeners := []; sockets := []; luck := fun n => n |}.

Example upload_echo : spec (upload "a" "host" 80) (a_file, an_echo) (fun _ answer => answer = Some "hello"%pstring).
Proof. apply (spec_exec 200). vm_compute. reflexivity. Qed.
End Both.

Module Scripts.
Import NetModelTest.
Definition script_count := script_count.
Definition replay := replay.
Definition ask := ask.
End Scripts.

Crane Extraction "net_model" Scripts.
