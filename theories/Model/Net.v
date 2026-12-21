(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   A pure model of a network, to prove programs on connections correct.

   What each event of [Effect/Net.v] does is defined here as a function on a
   [world], an ordinary value holding who can be reached, who will come, and
   the sockets of the program.  [Model/Spec.v] runs a program in it, and
   [Model/NetSpec.v] has the rules to prove programs correct with.

   The other side of a connection is a [peer], a function from what it has
   heard to what it has said, or another socket of the same program.

   What the program cannot know is up to the world's [luck]: how many of the
   bytes on their way a [receive] gets, whether a time limit strikes, when a
   broken connection is noticed.  A theorem about every world is one about
   every luck.

   Where the model is simpler than a network:
   - What is sent never waits for the other side to take it.  Two sides that
     both send much and receive nothing wait for each other in C++.
   - A handle nobody holds any more stays open; close it to have it closed.
   - Hosts are the same if their names are, or one is [""]; those waiting to
     be accepted are in the order the world gives, the program's own last, and
     as many as there are.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List PString.
From Crane Require Import Monad.ITree Effect.Net.
From Crane Require Export Model.Base.
Import ListNotations.
Local Abbreviation length := List.length.

(** * Worlds *)

(** What the other side does next, when all it said is received: it may say
    more, has finished, or the connection is broken. *)
Inductive ending : Set := Speaking | Finished | Broken.

(** Someone outside the program: having heard these bytes, and whether they
    are all, it has said these.  Hearing more, it should not take back what it
    said. *)
Definition peer : Set := bytes -> bool -> bytes * ending.

(** Who is at the other end: someone outside, or the socket of this
    number. *)
Inductive far_end : Set := Outside (p : peer) | Own (number : nat).

(** An aborted socket was closed without anyone having accepted it. *)
Inductive condition : Set := Living | Closed | Aborted.

(** One end of a connection: all that was sent from it, whether that is all
    there will be, how many bytes it has received, and whether it gives up
    waiting. *)
Record socket : Set := {
  other : far_end;
  sent : bytes;
  finished : bool;
  taken : nat;
  limited : bool;
  state : condition
}.

(** A port listened on, and who waits to be accepted. *)
Record listening : Set := {
  at_host : string;
  at_port : int;
  waiting : list far_end;
  open : bool
}.

Record world : Set := {
  servers : string -> int -> option peer;
  visitors : int -> list peer;
  free : string -> int -> bool;
  listeners : list listening;
  sockets : list socket;
  luck : nat -> nat
}.

(** Nobody there, and every port free. *)
Definition empty_world (luck : nat -> nat) : world :=
  {| servers := fun _ _ => None; visitors := fun _ => []; free := fun _ _ => true;
     listeners := []; sockets := []; luck := luck |}.

Definition set_sockets (l : list socket) (w : world) : world :=
  {| servers := servers w; visitors := visitors w; free := free w;
     listeners := listeners w; sockets := l; luck := luck w |}.
Definition set_listeners (l : list listening) (w : world) : world :=
  {| servers := servers w; visitors := visitors w; free := free w;
     listeners := l; sockets := sockets w; luck := luck w |}.
(** [w] after [luck] was asked twice, the most an event does. *)
Definition next_luck (w : world) : world :=
  {| servers := servers w; visitors := visitors w; free := free w;
     listeners := listeners w; sockets := sockets w; luck := fun n => luck w (S (S n)) |}.
(** Whether luck strikes, now. *)
Definition strikes (w : world) : bool := Nat.odd (luck w 0).

(** The socket of a connection, if it is not closed. *)
Definition living (w : world) (c : connection) : option socket :=
  let (number) := c in
  match nth_error (sockets w) number with
  | Some s => match state s with Living => Some s | _ => None end
  | None => None
  end.
Definition set_socket (c : connection) (s : socket) (w : world) : world :=
  let (number) := c in set_sockets (replace number s (sockets w)) w.

(** All that the other end of [s] has said, and its ending. *)
Definition heard (w : world) (s : socket) : bytes * ending :=
  match other s with
  | Outside p => p (sent s) (finished s)
  | Own i =>
    match nth_error (sockets w) i with
    | None => ([], Broken)
    | Some o =>
      (sent o,
       match state o with
       | Living => if finished o then Finished else Speaking
       (* closed with bytes it had not received, it lets go of the rest *)
       | Closed => if Nat.ltb (taken o) (length (sent s)) then Broken else Finished
       | Aborted => Broken
       end)
    end
  end.
(** The bytes on their way to [s]. *)
Definition coming (w : world) (s : socket) : bytes := skipn (taken s) (fst (heard w s)).
(** Whether the other end of [s] still listens. *)
Definition listened_to (w : world) (s : socket) : bool :=
  match other s with
  | Outside p => match snd (heard w s) with Broken => false | _ => true end
  | Own i => match nth_error (sockets w) i with Some o => match state o with Living => true | _ => false end | None => false end
  end.

Definition with_sent (s : socket) (b : bytes) : socket :=
  {| other := other s; sent := sent s ++ b; finished := finished s; taken := taken s; limited := limited s; state := state s |}.
Definition with_finished (s : socket) : socket :=
  {| other := other s; sent := sent s; finished := true; taken := taken s; limited := limited s; state := state s |}.
Definition with_taken (s : socket) (n : nat) : socket :=
  {| other := other s; sent := sent s; finished := finished s; taken := taken s + n; limited := limited s; state := state s |}.
Definition with_limited (s : socket) (b : bool) : socket :=
  {| other := other s; sent := sent s; finished := finished s; taken := taken s; limited := b; state := state s |}.
Definition with_state (s : socket) (c : condition) : socket :=
  {| other := other s; sent := sent s; finished := finished s; taken := taken s; limited := limited s; state := c |}.

(** A socket just connected to [e]. *)
Definition fresh (e : far_end) : socket :=
  {| other := e; sent := []; finished := false; taken := 0; limited := false; state := Living |}.
Definition add_socket (s : socket) (w : world) : world * option connection :=
  (set_sockets (sockets w ++ [s]) w, Some (model_connection (length (sockets w)))).

(** * What the events do *)

Definition same_host (a b : string) : bool :=
  match PrimString.compare a b with Eq => true | _ => false end.

(** The number of the listener that [host] and [port] reach. *)
Fixpoint reached (host : string) (port : int) (l : list listening) : option nat :=
  match l with
  | [] => None
  | x :: l =>
    if open x && PrimInt63.eqb port (at_port x) && (same_host host (at_host x) || same_host "" (at_host x) || same_host host "")
    then Some 0
    else option_map S (reached host port l)
  end%bool%pstring.

(** Connecting to the program itself makes both ends. *)
Definition connecting (w : world) (host : string) (port : int) : world * option connection :=
  if (PrimInt63.eqb port 0 || PrimInt63.ltb 65535 port)%bool then (w, None)
  else
    match reached host port (listeners w) with
    | Some i =>
      match nth_error (listeners w) i with
      | Some l =>
        let here := length (sockets w) in
        let l' := {| at_host := at_host l; at_port := at_port l; waiting := waiting l ++ [Own (S here)]; open := open l |} in
        (set_listeners (replace i l' (listeners w)) (set_sockets (sockets w ++ [fresh (Own (S here)); fresh (Own here)]) w),
         Some (model_connection here))
      | None => (w, None)
      end
    | None =>
      match servers w host port with
      | Some p => add_socket (fresh (Outside p)) w
      | None => (w, None)
      end
    end.

(** A port the program itself has, under another name of the host, may or may
    not be had again. *)
Definition listening_on (w : world) (host : string) (port : int) : world * option listener :=
  let port := if PrimInt63.eqb port 0 then PrimInt63.add 49152 (PrimInt63.mod (int_of (luck w 1)) 16384) else port in
  let taken :=
    match reached host port (listeners w) with
    | Some i => match nth_error (listeners w) i with
                | Some l => same_host host (at_host l) || strikes w
                | None => true
                end
    | None => false
    end%bool in
  if (PrimInt63.ltb 65535 port || negb (free w host port) || taken)%bool then (next_luck w, None)
  else
    (set_listeners (listeners w ++ [{| at_host := host; at_port := port; waiting := map Outside (visitors w port); open := true |}]) (next_luck w),
     Some (model_listener (length (listeners w)))).

Definition listening_at (w : world) (l : listener) : option listening :=
  let (number) := l in
  match nth_error (listeners w) number with
  | Some l => if open l then Some l else None
  | None => None
  end.
Definition set_listening (l : listener) (x : listening) (w : world) : world :=
  let (number) := l in set_listeners (replace number x (listeners w)) w.

(** An end nobody accepted is aborted. *)
Definition abort (e : far_end) (l : list socket) : list socket :=
  match e with
  | Own i => match nth_error l i with Some s => replace i (with_state s Aborted) l | None => l end
  | Outside _ => l
  end.

(** Take the next of the bytes coming, one at least; how many is luck. *)
Definition receiving (w : world) (c : connection) (n : int) : option (world * option string) :=
  match living w c with
  | None => Some (w, None)
  | Some s =>
    let broken := match snd (heard w s) with Broken => true | _ => false end in
    if PrimInt63.eqb n 0 then Some (next_luck w, if (broken && strikes w)%bool then None else Some ""%pstring)
    else
      if ((limited s || broken) && strikes w)%bool then Some (next_luck w, None)
      else
        match coming w s with
        | [] =>
          match snd (heard w s) with
          (* what broke a connection is told once, to a [send] perhaps, and
             then it is as if the other side had finished *)
          | Finished | Broken => Some (next_luck w, Some ""%pstring)
          | Speaking => if limited s then Some (next_luck w, None) else None
          end
        | b =>
          let count := Nat.min (Nat.min (read_count n) (S (luck w 1))) (length b) in
          Some (set_socket c (with_taken s count) (next_luck w), Some (of_list (firstn count b)))
        end
  end.

Definition sending (w : world) (c : connection) (s : string) : world * bool :=
  match to_list s with
  | [] => (w, true)
  | b =>
    match living w c with
    | None => (w, false)
    | Some k =>
      if finished k then (w, false)
      else if (negb (listened_to w k) && strikes w)%bool then (next_luck w, false)
      else (set_socket c (with_sent k b) (next_luck w), true)
    end
  end.

(** One event of [networkE]; [None] where it waits forever. *)
Definition perform_networkE {T} (e : networkE T) (w : world) : option (world * T) :=
  match e in networkE T return option (world * T) with
  | Connect host port => Some (connecting w host port)
  | ListenOn host port => Some (listening_on w host port)
  | ListeningPort l => Some (w, match listening_at w l with Some l => at_port l | None => 0%uint63 end)
  | Accept l =>
    match listening_at w l with
    | None => Some (w, None)
    | Some x =>
      match waiting x with
      | [] => None
      | e :: rest =>
        let w := set_listening l {| at_host := at_host x; at_port := at_port x; waiting := rest; open := true |} w in
        match e with
        | Own i => Some (w, Some (model_connection i))
        | Outside _ => Some (add_socket (fresh e) w)
        end
      end
    end
  | CloseListener l =>
    match listening_at w l with
    | None => Some (w, tt)
    | Some x =>
      Some (set_sockets (fold_right abort (sockets w) (waiting x))
              (set_listening l {| at_host := at_host x; at_port := at_port x; waiting := []; open := false |} w), tt)
    end
  | Send c s => Some (sending w c s)
  | Receive c n => receiving w c n
  | FinishSending c =>
    Some (match living w c with Some s => set_socket c (with_finished s) w | None => w end, tt)
  | SetTimeout c ms =>
    Some match living w c with
         | None => (w, false)
         | Some s =>
           (* a connection that is over may refuse *)
           let over := match snd (heard w s) with Speaking => false | _ => true end in
           if (over && strikes w)%bool then (next_luck w, false)
           else (set_socket c (with_limited s (negb (PrimInt63.eqb ms 0))) (next_luck w), true)
         end
  | CloseConnection c =>
    Some (match living w c with Some s => set_socket c (with_state s Closed) w | None => w end, tt)
  end.
#[export] Instance networkE_model : Modelled world networkE := @perform_networkE.
