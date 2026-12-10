(** Crane bug: a definition whose result is a function of [tree] becomes a
    method of [tree], the eta-expanded argument being [*this].  Its body
    turns a local fix into a loop, and the fix's unused accumulator
    parameter and the unused receiver are both named [_x0]:
      const crane::fn<std::optional<uint64_t>(tree)> &_x0 = [](...) {...};
      const tree &_x0 = *this;
    "redefinition of '_x0' with a different type".  Needs a second (nested)
    inductive [rose] in the module; without it [g] is not a method of
    [tree] and compiles.  Giving the accumulator a use (returning [acc])
    compiles too.
    Found by cranefuzz (round 46, FZ_SEP mode, seed 46007; not specific to
    separate extraction).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module MethodLoopUnusedParamNameClash.
Inductive tree : Type := Leaf : tree | Node : tree -> nat -> tree -> tree.
Inductive rose : Type := RNode : nat -> list rose -> rose.

Definition g (l0 : list nat) : tree -> option nat :=
  match l0 with
  | [] => fun _ => None
  | _ :: r =>
      let fix go (l : list nat) (acc : tree -> option nat) {struct l} : tree -> option nat :=
        match l with [] => fun _ => None | _ :: rest => go rest (fun _ => None) end
      in go r (fun _ => None)
  end.

Definition t : nat := match g [1; 2] Leaf with None => 1 | Some _ => 2 end.
End MethodLoopUnusedParamNameClash.

Crane Extraction "method_loop_unused_param_name_clash" MethodLoopUnusedParamNameClash.
