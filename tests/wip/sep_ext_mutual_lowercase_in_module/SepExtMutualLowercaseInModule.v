(** Crane bug: under Crane Separate Extraction, a mutual inductive with
    lowercase names declared inside a Module does not compile.  The forward
    declarations name the structs as in Rocq ([struct mterm; struct mlist;])
    while the definitions and every reference capitalise them ([struct
    Mterm], [std::shared_ptr<Mlist>]): "unknown type name 'Mlist'; did you
    mean 'mlist'?".  A single inductive in a Module, capitalised Rocq names,
    the same declarations at the file's top level, or Crane Extraction into
    one file, all compile.  Pre-existing (also before 54416f417).
    Found by cranefuzz (round 46, new FZ_SEP mode: every generated case
    fails on its prelude's mterm/mlist).
    Expected: compiles; [r = 6]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.

Module SepMutual.
Inductive mterm : Type := MLit : nat -> mterm | MAdd : mterm -> mlist -> mterm
with mlist : Type := MNil : mlist | MCons : mterm -> mlist -> mlist.

Fixpoint mt_obs (t : mterm) : nat :=
  match t with MLit n => n | MAdd a l => mt_obs a + ml_obs l end
with ml_obs (l : mlist) : nat :=
  match l with MNil => 1 | MCons t r => mt_obs t + ml_obs r end.

Definition r : nat := mt_obs (MAdd (MLit 2) (MCons (MLit 3) MNil)).
End SepMutual.

Crane Separate Extraction SepMutual.
