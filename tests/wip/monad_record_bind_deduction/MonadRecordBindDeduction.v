(** Crane bug: compile error, "no matching function for call to 'mbind'":
    "couldn't infer template argument 'B'".  A record holds the operations of
    a monad, polymorphic in the types they are used at, and is made for
    [option].  The projection is a template of [M], [A] and [B], and the call
    writes only the first:
      auto _cs = mbind<std::optional>(..);
    Next to [record_rank2_field_poly_ctor], whose fields are read at one type.
    Found by cranefuzz round 59 (hand probe).
    Expected: compiles; [t = 3]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.

Module MonadRecordBindDeduction.
Record monad (M : Type -> Type) : Type := mkmonad
  { mret : forall A, A -> M A;
    mbind : forall A B, M A -> (A -> M B) -> M B }.

Definition opt : monad option :=
  mkmonad _ (fun A x => Some x)
    (fun A B m k => match m with Some x => k x | None => None end).

Definition t : nat :=
  match mbind _ opt _ _ (Some 1) (fun x => mret _ opt _ (x + 2)) with
  | Some n => n
  | None => 0
  end.
End MonadRecordBindDeduction.

Crane Extraction "monad_record_bind_deduction" MonadRecordBindDeduction.
