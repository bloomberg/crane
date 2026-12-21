(** Regression (Ephyra round 37): [ITree.map f t] where [t] is a mapped
    effect operation, [get_env], in tail position.  [ITree.map] was skipped,
    so the call was written without its callee ([return <void, ...>(...)],
    clang: expected expression); an erased tree's [ITree.map] is now [f]
    applied to the result. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Corelib Require PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Monad.ITree Monad.Error Mapping.Std.Env.
Import Monads.
Import PrimString.PStringNotations.
Local Open Scope monad_scope.

Module ITreeMapEffectOperation.

(** Whether [name] is set: 1 or 0. *)
Definition is_set (name : PrimString.string) : itree (envE +' exceptE Err) nat :=
  ITree.map (fun o : option PrimString.string => match o with Some _ => 1 | None => 0 end)
    (get_env name).

(** Set [name], then ask whether it is set. *)
Definition set_then_check (name : PrimString.string) : itree (envE +' exceptE Err) nat :=
  set_env name "a"%pstring;;
  is_set name.

End ITreeMapEffectOperation.

Crane Extraction "itree_map_effect_operation" ITreeMapEffectOperation.
