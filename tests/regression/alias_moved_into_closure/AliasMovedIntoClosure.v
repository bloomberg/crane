(** A [let res := field r in] alias of a record field (found in qedb's
    [run_statement]), read after an erased-itree action whose closure also
    reads [r]. The alias is a reference into [r] ([const auto &res =
    r.lines;]), so its reads are reads of [r]: the closure, made whether
    or not [b] holds, must not take [r] by move while [res] is still read.
    [step b] writes "a" then "b" for both [b]. *)
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.
Import ITreeNotations.

Inductive outE : Type -> Type :=
| Out : PrimString.string -> outE unit.

Definition out {E} `{outE -< E} (s : PrimString.string) : itree E unit := embed (Out s).

Module AliasMovedIntoClosure.

Record report := { lines : list PrimString.string; tag : PrimString.string }.

Definition mk (n : nat) : report :=
  {| lines := match n with O => [] | S _ => ["a"; "b"] end; tag := "t" |}.

Definition when (b : bool) (t : itree outE unit) : itree outE unit :=
  if b then t else Ret tt.

Fixpoint outs (ls : list PrimString.string) : itree outE unit :=
  match ls with [] => Ret tt | l :: tl => out l ;; outs tl end.

Definition step (b : bool) (n : nat) : itree outE nat :=
  let r := mk n in
  let res := lines r in
  when b (out (tag r)) ;;
  outs res ;;
  Ret (length res).

End AliasMovedIntoClosure.

From Crane Require Mapping.Descriptor Mapping.Cpp.
Module EventMapping.
Import Crane.Mapping.Descriptor Crane.Mapping.Cpp PrimString.PStringNotations List.ListNotations.
Local Open Scope pstring_scope.
#[global] Instance outE_mapping (T : Type) : TypeMapping (outE T) :=
  event_family ["alias_moved_into_closure_helper.h"]
    [event (Ref Out) "out_impl(%a0)"].
End EventMapping.

Crane Extraction "alias_moved_into_closure" AliasMovedIntoClosure.
