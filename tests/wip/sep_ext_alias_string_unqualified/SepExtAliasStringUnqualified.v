(** Crane bug: under Crane Separate Extraction, Stdlib's [string] reached
    through a type alias in a submodule ([Definition t : Type := string])
    is written as the bare name [String] in the alias's uses:
    [Datatypes::List<String>::cons(...)], where [String] is the namespace
    of [String_.h] and the type is [String::String]: "unexpected namespace
    name 'String': expected expression".  The same function written at
    [string] directly, or outside the submodule, compiles.  The alias
    sibling of [sep_ext_cross_file_string] (fixed, for module types).
    Found by cranefuzz (round 46, FZ_SEP mode, seeds 46007/46008, through
    a module implementing a signature with [t := string]).
    Expected: compiles; [r = 2]. *)
From Crane Require Import Mapping.NatInt.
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
