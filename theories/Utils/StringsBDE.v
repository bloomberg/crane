(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Working with strings for the BDE flavor.

   Re-exports shared definitions from [StringsDefs.v], which describes them,
   and maps to [bsl::string]'s methods those that are single calls of them.
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Utils.StringsDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp StringCpp.
Local Open Scope pstring_scope.

(** [eqb] is [==]. *)
#[export] Instance str_eqb_mapping : OperationMapping (Ref Str.eqb) :=
  pure ["bsl_string_view.h"] ["a"; "b"] equal.
(** [starts_with] is the method of that name. *)
#[export] Instance str_starts_with_mapping : OperationMapping (Ref Str.starts_with) :=
  pure ["bsl_string_view.h"] ["t"; "s"] (holds "starts_with").
(** [ends_with] is the method of that name. *)
#[export] Instance str_ends_with_mapping : OperationMapping (Ref Str.ends_with) :=
  pure ["bsl_string_view.h"] ["t"; "s"] (holds "ends_with").
(** [search] is [find]. *)
#[export] Instance str_search_mapping : OperationMapping (Ref Str.search) :=
  pure ["bsl_algorithm.h"; "cstddef"; "cstdint"; "bsl_string_view.h"] ["t"; "s"; "i"] (searched "bsl" "find" "t").
(** [search_any] is [find_first_of]. *)
#[export] Instance str_search_any_mapping : OperationMapping (Ref Str.search_any) :=
  pure ["bsl_algorithm.h"; "cstddef"; "cstdint"; "bsl_string_view.h"] ["set"; "s"; "i"] (searched "bsl" "find_first_of" "set").
(** [search_other] is [find_first_not_of]. *)
#[export] Instance str_search_other_mapping : OperationMapping (Ref Str.search_other) :=
  pure ["bsl_algorithm.h"; "cstddef"; "cstdint"; "bsl_string_view.h"] ["set"; "s"; "i"] (searched "bsl" "find_first_not_of" "set").
(** [end_of_other] is one more than [find_last_not_of]. *)
#[export] Instance str_end_of_other_mapping : OperationMapping (Ref Str.end_of_other) :=
  pure ["cstdint"; "bsl_string_view.h"] ["set"; "s"] end_of_other_cpp.
(** [append] is [+] on a string that is moved. *)
#[export] Instance str_append_mapping : OperationMapping (Ref Str.append) :=
  growing ["bsl_string.h"] "t" ReadCanonical (Arg "t").
(** [push] is the same with a character. *)
#[export] Instance str_push_mapping : OperationMapping (Ref Str.push) :=
  growing ["bsl_string.h"] "b" Read (wrap Char (Arg "b")).
(** [of_int] is [bsl::to_string]. *)
#[export] Instance str_of_int_mapping : OperationMapping (Ref Str.of_int) :=
  pure ["bsl_string.h"] ["n"] (Call "bsl::to_string" [] [Arg "n"]).
(** [between] is [substr].  Where [j] is before [i], the count wraps to one
    past the end, as Rocq's does. *)
#[export] Instance str_between_mapping : OperationMapping (Ref Str.between) :=
  pure ["bsl_algorithm.h"; "cstddef"; "bsl_string.h"] ["s"; "i"; "j"]
    (part "bsl" [Binop (Sub Unchecked) (to_size (Arg "j")) (to_size (Arg "i"))]).
(** [from] is [substr] too. *)
#[export] Instance str_from_mapping : OperationMapping (Ref Str.from) :=
  pure ["bsl_algorithm.h"; "cstddef"; "bsl_string.h"] ["s"; "i"] (part "bsl" []).
