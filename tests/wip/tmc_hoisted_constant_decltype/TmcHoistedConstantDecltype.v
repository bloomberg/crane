(** Crane bug: under [Set Crane Loopify] and [Set Crane SharedVariant],
    a recursive function whose recursive call sits in a constructor field
    (tail modulo cons) and whose other field is a closed constructor term
    ([MCons (MLit 0) (MCons (MLit 0) MNil)]).  The closed term is hoisted
    to a [static const] ({!Cpp_passes.Constants}), but the cell the loop
    builds also names it in a type,
    [std::make_shared<std::decay_t<decltype(crane::constant(...))>>(k_1)]:
    the hoisting rewrites expressions and not the expressions inside a
    type, so the marker [crane::constant] (which has no definition) is
    printed: "no member named 'constant' in namespace 'crane'".  Without
    either flag it compiles.
    Found by cranefuzz (round 49, FZ_FUN_POLY=0 mode, seed 49012).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Set Crane SharedVariant.

Module TmcHoistedConstantDecltype.
Inductive mterm : Type := MLit : nat -> mterm | MAdd : mterm -> mlist -> mterm
with mlist : Type := MNil : mlist | MCons : mterm -> mlist -> mlist.

Fixpoint g (l : list bool) : mterm :=
  match l with
  | [] => MLit 0
  | _ :: r => MAdd (g r) (MCons (MLit 0) (MCons (MLit 0) MNil))
  end.

Definition t : nat := match g [true; false] with MAdd _ _ => 1 | MLit _ => 0 end.
End TmcHoistedConstantDecltype.

Crane Extraction "tmc_hoisted_constant_decltype" TmcHoistedConstantDecltype.
