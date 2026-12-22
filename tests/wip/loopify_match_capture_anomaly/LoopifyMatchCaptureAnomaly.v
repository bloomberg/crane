(** Crane bug: extraction of [f] stops with an anomaly,
      Crane: a declaration reached the printer holding a capture that runs
      in place, which only a lowered declaration may hold in ...f
    Under [Loopify], [f] rebuilds a constructor from its recursive call and
    from a match on the same field, one branch of which gives the
    constructor's [option d] field back.  A [list] of the type itself fails
    alike ([g]); at [option nat] or [list nat] it extracts.  The anomaly is raised with and without
    [CRANE_CHECK_IR].
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: extracts; [t = 1], [t_list = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Module LoopifyMatchCaptureAnomaly.
Inductive d : Type := E : d | N : d -> option d -> d.

Fixpoint f (t : d) : d :=
  match t with
  | E => E
  | N q o => N (f q) (match q with E => None | _ => o end)
  end.

Definition t : nat :=
  match f (N (N E None) (Some E)) with N _ (Some _) => 1 | _ => 2 end.

Inductive tr : Type := L : tr | B : tr -> list tr -> tr.

Fixpoint g (x : tr) : tr :=
  match x with
  | L => L
  | B q o => B (g q) (match q with L => [] | _ => o end)
  end.

Definition t_list : nat :=
  match g (B (B L []) [L]) with B _ [_] => 1 | _ => 2 end.
End LoopifyMatchCaptureAnomaly.

Crane Extraction "loopify_match_capture_anomaly" LoopifyMatchCaptureAnomaly.
