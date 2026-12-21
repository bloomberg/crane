(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Working with strings for the standard library flavor.

   Re-exports shared definitions from [StringsDefs.v], which describes them,
   and maps to [std::string]'s methods those that are single calls of them.
*)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.
From Crane Require Export Utils.StringsDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp StringCpp.
Local Open Scope pstring_scope.

(** [eqb] is [==]. *)
#[export] Instance str_eqb_mapping : OperationMapping (Ref Str.eqb) :=
  pure ["string_view"] ["a"; "b"] equal.
(** [starts_with] is the method of that name. *)
#[export] Instance str_starts_with_mapping : OperationMapping (Ref Str.starts_with) :=
  pure ["string_view"] ["t"; "s"] (holds "starts_with").
(** [ends_with] is the method of that name. *)
#[export] Instance str_ends_with_mapping : OperationMapping (Ref Str.ends_with) :=
  pure ["string_view"] ["t"; "s"] (holds "ends_with").
(** [search] is [find]. *)
#[export] Instance str_search_mapping : OperationMapping (Ref Str.search) :=
  pure ["algorithm"; "cstddef"; "cstdint"; "string_view"] ["t"; "s"; "i"] (searched "std" "find" "t").
(** [search_any] is [find_first_of]. *)
#[export] Instance str_search_any_mapping : OperationMapping (Ref Str.search_any) :=
  pure ["algorithm"; "cstddef"; "cstdint"; "string_view"] ["set"; "s"; "i"] (searched "std" "find_first_of" "set").
(** [search_other] is [find_first_not_of]. *)
#[export] Instance str_search_other_mapping : OperationMapping (Ref Str.search_other) :=
  pure ["algorithm"; "cstddef"; "cstdint"; "string_view"] ["set"; "s"; "i"] (searched "std" "find_first_not_of" "set").
(** [end_of_other] is one more than [find_last_not_of]. *)
#[export] Instance str_end_of_other_mapping : OperationMapping (Ref Str.end_of_other) :=
  pure ["cstdint"; "string_view"] ["set"; "s"] end_of_other_cpp.
(** [append] is [+] on a string that is moved. *)
#[export] Instance str_append_mapping : OperationMapping (Ref Str.append) :=
  growing ["string"] "t" ReadCanonical (Arg "t").
(** [push] is the same with a character. *)
#[export] Instance str_push_mapping : OperationMapping (Ref Str.push) :=
  growing ["string"] "b" Read (wrap Char (Arg "b")).
(** [of_int] is [std::to_string]. *)
#[export] Instance str_of_int_mapping : OperationMapping (Ref Str.of_int) :=
  pure ["string"] ["n"] (Call "std::to_string" [] [Arg "n"]).
(** [between] is [substr].  Where [j] is before [i], the count wraps to one
    past the end, as Rocq's does. *)
#[export] Instance str_between_mapping : OperationMapping (Ref Str.between) :=
  pure ["algorithm"; "cstddef"; "string"] ["s"; "i"; "j"]
    (part "std" [Binop (Sub Unchecked) (to_size (Arg "j")) (to_size (Arg "i"))]).
(** [from] is [substr] too. *)
#[export] Instance str_from_mapping : OperationMapping (Ref Str.from) :=
  pure ["algorithm"; "cstddef"; "string"] ["s"; "i"] (part "std" []).
