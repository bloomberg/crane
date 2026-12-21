(** Under Crane Separate Extraction, Stdlib's [string] reached through a
    type alias in a submodule ([Definition t : Type := string]) was written
    as the bare name [String] in a constructor's template argument:
    [Datatypes::List<String>::cons(...)], where [String] is the namespace of
    [String_.h] and the type is [String::String].  The argument was the
    inductive as lowered in its own module, spelled bare there, and its head
    was resolved as a plain global's.  A bare inductive written where it is
    not local is now qualified as its namespaced spelling is:
    [Datatypes::List<String::String>].  The alias sibling of
    [sep_ext_cross_file_string] (for module types).
    Found by cranefuzz (round 46, FZ_SEP mode, seeds 46007/46008).
    Expected: compiles; [r = 2]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List Strings.String.
Import ListNotations.

Module SepExtAliasStringUnqualified.
Definition hd_or {A : Type} (d : A) (l : list A) : A :=
  match l with [] => d | x :: _ => x end.

Module M.
  Definition t : Type := string.
  Definition op (v : t) : t := hd_or v ["ab"%string].
End M.

Definition r : nat := String.length (M.op "xyz"%string).
End SepExtAliasStringUnqualified.

Crane Separate Extraction SepExtAliasStringUnqualified.
