(** A definition whose result is a function of [tree] becomes a method of
    [tree], the eta-expanded argument being [*this].  Its body turns a local
    fix into a loop, called once and opened in place, its parameters bound
    to the call's arguments.  The fix's unused accumulator (an anonymous
    binder, [_x]) and its eta-expanded parameter ([x]) were renamed apart
    as [_lc1] before each, which spells both [_lc1_x], so they came back
    under one name:
      const crane::fn<std::optional<uint64_t>(tree)> &_x0 = [](...) {...};
      const tree &_x0 = *this;
    Opening a lambda now mints one distinct name per binder name; the
    receiver is [x0].  Needs a second (nested) inductive [rose] in the
    module, without which [g] is not a method of [tree] and its argument
    is no [*this] needing a binding.
    Found by cranefuzz (round 46, FZ_SEP mode, seed 46007; not specific to
    separate extraction).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt.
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
