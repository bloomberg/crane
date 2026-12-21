(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Network effects for the BDE flavor.

   Re-exports shared definitions from [NetDefs.v], which describes them, and
   adds C++ extraction mappings to POSIX sockets.
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Monads.NetDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp NetCpp.
Local Open Scope pstring_scope.

(** A handle is a shared descriptor: the last copy gone closes it. *)
#[export] Instance listener_mapping : TypeMapping listener :=
  value_type ["bsl_memory.h"; "unistd.h"] (socket_type "bsl") UnknownCopy.
#[export] Instance connection_mapping : TypeMapping connection :=
  value_type ["bsl_memory.h"; "unistd.h"] (socket_type "bsl") UnknownCopy.

(** The headers of the operations. *)
Definition network_headers : list PrimString.string :=
  ["bsl_algorithm.h"; "cerrno"; "csignal"; "cstddef"; "cstdlib"; "bsl_memory.h"; "netdb.h"; "netinet/in.h"; "bsl_string.h"; "sys/socket.h"; "sys/time.h"; "sys/types.h"; "unistd.h"; "utility"].

(** [networkE] events, by the statements of [NetCpp]. *)
#[export] Instance networkE_mapping (T : Type) : TypeMapping (networkE T) :=
  event_family network_headers
    [event_statements (Ref (@Connect)) (connect_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@ListenOn)) (listen_on_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@ListeningPort)) (listening_port_body "bsl" (Arg "0"));
     event_statements (Ref (@Accept)) (accept_body "bsl" (Arg "0"));
     event_statements (Ref (@CloseListener)) (close_body (Arg "0"));
     event_statements (Ref (@Send)) (send_body (Arg "0") (Arg "1"));
     event_statements (Ref (@Receive)) (receive_body "bsl" (Arg "0") (Arg "1"));
     event_statements (Ref (@FinishSending)) (finish_sending_body (Arg "0"));
     event_statements (Ref (@SetTimeout)) (set_timeout_body (Arg "0") (Arg "1"));
     event_statements (Ref (@CloseConnection)) (close_body (Arg "0"))].

(** [connect] is [connect_body]. *)
#[export] Instance connect_mapping : OperationMapping (Ref (@connect)) :=
  effect_cpp network_headers ["host"; "port"]
    (Statements (connect_body "bsl" (Arg "host") (Arg "port"))).
(** [listen_on] is [listen_on_body]. *)
#[export] Instance listen_on_mapping : OperationMapping (Ref (@listen_on)) :=
  effect_cpp network_headers ["host"; "port"]
    (Statements (listen_on_body "bsl" (Arg "host") (Arg "port"))).
(** [listening_port] is [listening_port_body]. *)
#[export] Instance listening_port_mapping : OperationMapping (Ref (@listening_port)) :=
  effect_cpp network_headers ["l"]
    (Statements (listening_port_body "bsl" (Arg "l"))).
(** [accept] is [accept_body]. *)
#[export] Instance accept_mapping : OperationMapping (Ref (@accept)) :=
  effect_cpp network_headers ["l"]
    (Statements (accept_body "bsl" (Arg "l"))).
(** [close_listener] is [close_body]. *)
#[export] Instance close_listener_mapping : OperationMapping (Ref (@close_listener)) :=
  effect_cpp network_headers ["l"]
    (Statements (close_body (Arg "l"))).
(** [send] is [send_body]. *)
#[export] Instance send_mapping : OperationMapping (Ref (@send)) :=
  effect_cpp network_headers ["c"; "s"]
    (Statements (send_body (Arg "c") (Arg "s"))).
(** [receive] is [receive_body]. *)
#[export] Instance receive_mapping : OperationMapping (Ref (@receive)) :=
  effect_cpp network_headers ["c"; "n"]
    (Statements (receive_body "bsl" (Arg "c") (Arg "n"))).
(** [finish_sending] is [finish_sending_body]. *)
#[export] Instance finish_sending_mapping : OperationMapping (Ref (@finish_sending)) :=
  effect_cpp network_headers ["c"]
    (Statements (finish_sending_body (Arg "c"))).
(** [set_timeout] is [set_timeout_body]. *)
#[export] Instance set_timeout_mapping : OperationMapping (Ref (@set_timeout)) :=
  effect_cpp network_headers ["c"; "ms"]
    (Statements (set_timeout_body (Arg "c") (Arg "ms"))).
(** [close_connection] is [close_body]. *)
#[export] Instance close_connection_mapping : OperationMapping (Ref (@close_connection)) :=
  effect_cpp network_headers ["c"]
    (Statements (close_body (Arg "c"))).
