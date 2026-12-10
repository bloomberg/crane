(** Crane bug: [fold_left] over an empty list whose initial accumulator is
    a non-recursive local fix applied to string lists.  The fix is inlined
    into a match on its first argument, and the scrutinee is written
    [List<std::string>(crane::any_cast<List<crane::obj>>(
    List<std::string>::cons("", ...)))]: a [List<std::string>] read at the
    element-erased shape it was never stored in, so the program aborts with
    an uncaught [std::bad_any_cast].  The same with [list nat] or
    [list bool], without the [fold_left], or with a recursive fix, runs.
    Not specific to separate extraction, where cranefuzz found it.
    Found by cranefuzz (round 46, FZ_SEP mode, seed 46009).
    Expected: runs; [t = 1]. *)
From Crane Require Import Mapping.NatInt.
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module InlinedFixStringListAnyCast.
Definition t : nat :=
  length (fold_left (fun (acc : list string) (_ : nat) => acc) []
    (let fix go (l acc : list string) {struct l} : list string :=
       match l with [] => [] | _ :: _ => acc end
     in go [""%pstring; "a"%pstring] ["b"%pstring])).
End InlinedFixStringListAnyCast.

Crane Extraction "inlined_fix_string_list_any_cast" InlinedFixStringListAnyCast.
