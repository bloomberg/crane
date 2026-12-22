(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Network effects (flavor-independent): connections over TCP.

   A client [connect]s to a host and port; a server [listen_on]s one and
   [accept]s whoever connects.  Either way there is a [connection], two
   streams of bytes, one each way, that begin and end:

<<
   (* Send a request, and answer with all that comes back. *)
   Definition ask (host : string) (port : int) (request : string) : itree networkE (option string) :=
     connected <- connect host port ;;
     match connected with
     | None => Ret None
     | Some c =>
       send c request ;;
       finish_sending c ;;
       receive_all c 1000000
     end.
>>

   The model:
   - A run of bytes is a [string], as in [PrimString].  A stream keeps their
     order, and not how they were divided: what is sent at once may be
     received in parts, and what was sent in parts at once.  So [receive]
     answers with some of what is to come, and [receive_exactly] and
     [receive_all] are for a given amount, and for the whole.
   - Receiving waits until there is something to answer with, forever unless
     a [set_timeout] says how long.  So does [accept].
   - Copies of a handle are the same connection.  It is closed when the last
     copy is gone, or by [close_connection].

   Nothing here raises an error.  An operation that can fail says so in its
   result ([None], [false]).

   Security note: hosts and ports reach the operating system as they are
   given, so a program taking them from untrusted input can be made to
   connect to any machine it can reach, itself among them (CWE-918).  Nothing
   is encrypted, and nobody's identity is checked (CWE-319).  What is
   received is the other side's choice: [receive_all] takes the most to accept
   (CWE-400).

   The first socket made has the process ignore SIGPIPE, which otherwise ends
   it when the other side is gone.

   [Model/Net.v] says what each operation does to a pure model of a network,
   and [Model/NetSpec.v] has the rules to prove programs correct in it.

   Contains the effect inductive, the operations, and the C++ that performs
   them, for the library in either namespace.  Flavor files ([Mapping/Std/Net.v],
   [Mapping/BDE/Net.v]) re-export this module and add the extraction mappings.
*)
From Corelib Require Import PrimInt63 PrimString.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.
Import ITreeNotations.
Local Open Scope itree_scope.

(** * Effects *)

(** A port that is listened on, and one end of a connection: in C++ sockets,
    in the model ([Model/Net.v]) their numbers.  Only the model may build one or
    look inside: a program doing so does not extract. *)
Inductive listener : Set := model_listener (number : nat).
Inductive connection : Set := model_connection (number : nat).

(** Operations on the network; each is described at the function performing
    it, below. *)
Inductive networkE : Type -> Type :=
| Connect : string -> int -> networkE (option connection)
| ListenOn : string -> int -> networkE (option listener)
| ListeningPort : listener -> networkE int
| Accept : listener -> networkE (option connection)
| CloseListener : listener -> networkE unit
| Send : connection -> string -> networkE bool
| Receive : connection -> int -> networkE (option string)
| FinishSending : connection -> networkE unit
| SetTimeout : connection -> int -> networkE bool
| CloseConnection : connection -> networkE unit.

(** * Connecting *)

(** Connect to [port] of [host], a name or an address.  [None] if nobody
    there answers. *)
Definition connect {E} `{networkE -< E} (host : string) (port : int) : itree E (option connection) :=
  embed (Connect host port).
(** Listen on [port] of [host], one of this machine's names or addresses:
    ["127.0.0.1"] is reached from this machine alone, and [""] is all of them.
    Port 0 is any that is free ([listening_port]).  [None] if it cannot be had,
    being taken or reserved. *)
Definition listen_on {E} `{networkE -< E} (host : string) (port : int) : itree E (option listener) :=
  embed (ListenOn host port).
(** The port listened on; 0 once closed. *)
Definition listening_port {E} `{networkE -< E} (l : listener) : itree E int :=
  embed (ListeningPort l).
(** Wait for someone to connect.  [None] if the listener is closed. *)
Definition accept {E} `{networkE -< E} (l : listener) : itree E (option connection) :=
  embed (Accept l).
(** Stop listening.  Connections accepted stay.  Closing twice is harmless. *)
Definition close_listener {E} `{networkE -< E} (l : listener) : itree E unit :=
  embed (CloseListener l).

(** * Talking *)

(** Send all the bytes of [s], after those sent before.  [false] if they were
    not all taken, the connection being closed or broken.  [true] does not say
    that they arrived: only an answer does. *)
Definition send {E} `{networkE -< E} (c : connection) (s : string) : itree E bool :=
  embed (Send c s).
(** The next bytes from the other side: at least one, and at most [n], or
    [PrimString.max_length] if that is less.  [Some ""] if it has finished
    sending and all has been received, or [n] is 0.  [None] if the connection
    is closed or broken, or nothing came in the time there is
    ([set_timeout]). *)
Definition receive {E} `{networkE -< E} (c : connection) (n : int) : itree E (option string) :=
  embed (Receive c n).
(** Tell the other side that there is no more to come.  It may go on
    sending. *)
Definition finish_sending {E} `{networkE -< E} (c : connection) : itree E unit :=
  embed (FinishSending c).
(** From now on, give up a [receive] or [send] on [c] that waits for [ms]
    milliseconds; for 0, never.  [false] if it could not be set. *)
Definition set_timeout {E} `{networkE -< E} (c : connection) (ms : int) : itree E bool :=
  embed (SetTimeout c ms).
(** Close the connection, for every copy of the handle.  Closing twice is
    harmless. *)
Definition close_connection {E} `{networkE -< E} (c : connection) : itree E unit :=
  embed (CloseConnection c).

(** * Receiving a given amount *)

(** One step of [receive_exactly], after receiving [sofar]. *)
Definition receive_more {E} `{networkE -< E} (c : connection) (n : int) (sofar : string)
  : itree E (string + option string) :=
  if PrimInt63.leb n (PrimString.length sofar) then Ret (inr (Some sofar))
  else
    received <- receive c (PrimInt63.sub n (PrimString.length sofar)) ;;
    Ret match received with
        | Some more =>
          if PrimInt63.eqb (PrimString.length more) 0 then inr None else inl (PrimString.cat sofar more)
        | None => inr None
        end.

(** The next [n] bytes, all of them.  [None] if the other side finishes or
    fails before, or [n] is more than [PrimString.max_length] (16777211); the
    bytes that did come are then lost. *)
Definition receive_exactly {E} `{networkE -< E} (c : connection) (n : int) : itree E (option string) :=
  if PrimInt63.leb n 16777211 then ITree.iter (fun sofar => receive_more c n sofar) ""%pstring
  else Ret None.

(** One step of [receive_all], after receiving [sofar]. *)
Definition receive_rest {E} `{networkE -< E} (c : connection) (limit : int) (sofar : string)
  : itree E (string + option string) :=
  received <- receive c 65536 ;;
  Ret match received with
      | Some more =>
        if PrimInt63.eqb (PrimString.length more) 0 then inr (Some sofar)
        else if PrimInt63.leb (PrimString.length more) (PrimInt63.sub limit (PrimString.length sofar))
        then inl (PrimString.cat sofar more)
        else inr None
      | None => inr None
      end.

(** All the bytes until the other side finishes sending.  [None] if it fails
    before, or sends more than [limit] or [PrimString.max_length]
    (16777211). *)
Definition receive_all {E} `{networkE -< E} (c : connection) (limit : int) : itree E (option string) :=
  let limit := if PrimInt63.leb limit 16777211 then limit else 16777211%uint63 in
  ITree.iter (fun sofar => receive_rest c limit sofar) ""%pstring.

(** * The C++

    POSIX sockets, there being none in the standard library.  A handle shares
    the descriptor, -1 once closed, so that no other file given the same
    number is mistaken for it.  A call that a signal interrupts is made
    again. *)
Module NetCpp.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Section Bodies.
Variable ns : string.

(** The name [x] of the library. *)
Definition lib (x : string) : string := cat ns (cat "::" x).

(** The type of a handle: a shared descriptor, closed with its last owner. *)
Definition socket_type : TypeExpr := Apply (lib "shared_ptr") [TypeArg (Name "int")].

(** The descriptor of the handle [s]. *)
Definition descriptor (s : Term) : Term := Unop Deref s.

(** [-1]. *)
Definition none : Term := lit (-1).
Definition is_error (x : Term) : Term := Binop Less x (lit 0).
Definition is_zero (x : Term) : Term := Binop Equal x (lit 0).

(** The handle of the descriptor [fd], if it is one. *)
Definition some_socket (fd : Term) : Stmt :=
  some_if (Binop GreaterEq fd (lit 0))
    (Build socket_type [Call "new int" [] [fd]; Verbatim "[](int *fd) { ::close(*fd); delete fd; }"]).

(** Declare [x], of type [t], as [call], made again while [interrupted]. *)
Definition retrying (x t : string) (call interrupted : Term) : list Stmt :=
  [Init x (Name t) call; While (Binop And (is_error (Var x)) interrupted) [Assign (Var x) call]].
Definition errno_is (e : string) : Term := Binop Equal (Verbatim "errno") (Verbatim e).

(** Declare "fd" as a socket for the first address of [host] and [port] with
    which [works] holds, or -1.  An empty [host] is every address. *)
Definition open_socket (host port : Term) (flags : string) (works : Term -> Term -> Term) : list Stmt :=
  let at_ field := Member (Unop Deref (Var "address")) field in
  [Do (Call "std::signal" [] [Verbatim "SIGPIPE"; Verbatim "SIG_IGN"]);
   Init "hints" (Name "addrinfo") (Build (Name "addrinfo") []);
   Assign (Member (Var "hints") "ai_socktype") (Verbatim "SOCK_STREAM");
   Assign (Member (Var "hints") "ai_flags") (Verbatim flags);
   Init "addresses" (Pointer (Name "addrinfo")) (Verbatim "nullptr");
   Init "fd" (Name "int") none;
   If (Binop And (Binop LessEq port (lit 65535))
         (is_zero (Call "::getaddrinfo" []
           [Cond (Method host "empty" []) (Verbatim "nullptr") (Method host "c_str" []);
            Method (Call (lib "to_string") [] [port]) "c_str" [];
            Unop AddressOf (Var "hints"); Unop AddressOf (Var "addresses")])))
     [Init "address" (Pointer (Name "addrinfo")) (Var "addresses");
      While (Binop And (is_error (Var "fd")) (Binop NotEqual (Var "address") (Verbatim "nullptr")))
        [Assign (Var "fd") (Call "::socket" [] [at_ "ai_family"; at_ "ai_socktype"; at_ "ai_protocol"]);
         If (Binop And (Binop GreaterEq (Var "fd") (lit 0)) (Unop Not (works (at_ "ai_addr") (at_ "ai_addrlen"))))
           [Do (Call "::close" [] [Var "fd"]); Assign (Var "fd") none] [];
         Assign (Var "address") (at_ "ai_next")];
      Do (Call "::freeaddrinfo" [] [Var "addresses"])] []].

Definition connect_body (host port : Term) : list Stmt :=
  open_socket host port "AI_NUMERICSERV"
    (fun address length => is_zero (Call "::connect" [] [Var "fd"; address; length]))
  ++ [some_socket (Var "fd")].

(** A port just given up may be had again at once ([SO_REUSEADDR]). *)
Definition listen_on_body (host port : Term) : list Stmt :=
  Init "yes" (Name "int") (lit 1)
  :: open_socket host port "AI_NUMERICSERV | AI_PASSIVE"
       (fun address length =>
          Binop And
            (Binop And
               (is_zero (Call "::setsockopt" []
                  [Var "fd"; Verbatim "SOL_SOCKET"; Verbatim "SO_REUSEADDR"; Unop AddressOf (Var "yes");
                   Call "sizeof" [] [Var "yes"]]))
               (is_zero (Call "::bind" [] [Var "fd"; address; length])))
            (is_zero (Call "::listen" [] [Var "fd"; Verbatim "SOMAXCONN"])))
  ++ [some_socket (Var "fd")].

(** The port of a socket's address, as text, from [getnameinfo]. *)
Definition listening_port_body (l : Term) : list Stmt :=
  let address := Call "reinterpret_cast" [Pointer (Name "sockaddr")] [Unop AddressOf (Var "address")] in
  [Init "address" (Name "sockaddr_storage") (Build (Name "sockaddr_storage") []);
   Init "length" (Name "socklen_t") (Call "sizeof" [] [Var "address"]);
   Declare "port" (Name (lib "string")) [Verbatim "NI_MAXSERV"; Verbatim "'\0'"];
   Bind "known" (Binop And
     (is_zero (Call "::getsockname" [] [descriptor l; address; Unop AddressOf (Var "length")]))
     (is_zero (Call "::getnameinfo" []
        [address; Var "length"; Verbatim "nullptr"; lit 0; Method (Var "port") "data" [];
         Call "static_cast" [Name "socklen_t"] [Method (Var "port") "size" []]; Verbatim "NI_NUMERICSERV"])));
   Return (Cond (Var "known") (Call "std::atoi" [] [Method (Var "port") "c_str" []]) (lit 0))].

(** One that gave up before it was accepted is not one. *)
Definition accept_body (l : Term) : list Stmt :=
  retrying "fd" "int" (Call "::accept" [] [descriptor l; Verbatim "nullptr"; Verbatim "nullptr"])
    (Binop Or (errno_is "EINTR") (errno_is "ECONNABORTED"))
  ++ [some_socket (Var "fd")].

Definition close_body (s : Term) : list Stmt :=
  [Do (Call "::close" [] [Call "std::exchange" [] [descriptor s; none]])].

Definition send_body (c s : Term) : list Stmt :=
  [Init "sent" (Int Size) (lit 0);
   Init "count" (Name "ssize_t") (lit 0);
   While (Binop And (Binop GreaterEq (Var "count") (lit 0)) (Binop Less (Var "sent") (Method s "size" [])))
     [Assign (Var "count")
        (Call "::send" []
           [descriptor c; Binop (Add Unchecked) (Method s "data" []) (Var "sent");
            Binop (Sub Unchecked) (Method s "size" []) (Var "sent"); lit 0]);
      If (Binop GreaterEq (Var "count") (lit 0))
        [Assign (Var "sent") (Binop (Add Unchecked) (Var "sent") (to_size (Var "count")))]
        [If (errno_is "EINTR") [Assign (Var "count") (lit 0)] []]];
   Return (Binop Equal (Var "sent") (Method s "size" []))].

(** Nothing is asked of the system for no bytes, unless the connection is
    closed: where [recv] of 0 bytes waits for one to come (Linux), it could wait
    forever. *)
Definition receive_body (c n : Term) : list Stmt :=
  let recv := Call "::recv" [] [descriptor c; Method (Var "bytes") "data" []; Method (Var "bytes") "size" []; lit 0] in
  [Declare "bytes" (Name (lib "string"))
     [to_size (Call (lib "min") [Int I64] [n; IntLit I64 16777211]); Verbatim "'\0'"];
   Init "count" (Name "ssize_t")
     (Cond (Binop And (Method (Var "bytes") "empty" []) (Binop GreaterEq (descriptor c) (lit 0))) (lit 0) recv);
   While (Binop And (is_error (Var "count")) (errno_is "EINTR")) [Assign (Var "count") recv]]
  ++ [Do (Method (Var "bytes") "resize" [to_size (Call (lib "max") [Name "ssize_t"] [Var "count"; lit 0])]);
      some_if (Binop GreaterEq (Var "count") (lit 0)) (Call "std::move" [] [Var "bytes"])].

Definition finish_sending_body (c : Term) : list Stmt :=
  [Do (Call "::shutdown" [] [descriptor c; Verbatim "SHUT_WR"])].

Definition set_timeout_body (c ms : Term) : list Stmt :=
  let set option :=
    is_zero (Call "::setsockopt" []
      [descriptor c; Verbatim "SOL_SOCKET"; Verbatim option; Unop AddressOf (Var "limit"); Call "sizeof" [] [Var "limit"]]) in
  [Init "limit" (Name "timeval") (Build (Name "timeval") []);
   Assign (Member (Var "limit") "tv_sec") (Binop Div ms (lit 1000));
   Assign (Member (Var "limit") "tv_usec")
     (Call "static_cast" [Name "suseconds_t"] [Binop (Mul Unchecked) (Binop Mod ms (lit 1000)) (lit 1000)]);
   Return (Binop And (set "SO_RCVTIMEO") (set "SO_SNDTIMEO"))].

End Bodies.
End NetCpp.
