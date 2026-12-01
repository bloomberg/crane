(** Crane bug (Ephyra round 37, pre-existing): [ITree.map f t] where [t] is
    a mapped effect operation, [get_env], in tail position.  Expected: [f]
    applied to the value the operation returns.  Actual: the call is
    written without its callee, [return <void, std::optional<std::string>,
    uint64_t>(...)] (clang: expected expression). *)
From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From Corelib Require PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Monads.ITree Monads.Error Monads.Env.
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
