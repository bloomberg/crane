(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the check of
    coercion positions.  An action taken from an option that is itself chosen by
    a match is run in a [bind]; for [None], [orelse] at [get_line] is run
    instead.  Neither the [bind] nor [orelse] alone is enough, and
    [Ret] is the ITree library's notation.  The C++ is
    right with the check off.
    Found by cranefuzz round 58 (FZ_EFFX, FZ_SEP).
    Expected: extracts; [t] prints nothing and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module OptionActionMatchCoercionPositionIr.
Definition orelse {A : Type} (m : itree ioE (option A)) (k : itree ioE A)
  : itree ioE A :=
  o <- m ;; match o with Some x => Ret x | None => k end.

Definition f (l : list bool) : itree ioE (option string) :=
  s <- match (match l with [] => Some (Ret "hey") | _ :: _ => None end) with
       | Some m => m
       | None => orelse try_get_line get_line
       end ;;
  Ret (Some s).

Definition t : itree ioE nat :=
  o <- f [] ;; Ret (match o with Some _ => 1 | None => 0 end).
End OptionActionMatchCoercionPositionIr.

Crane Extraction "option_action_match_coercion_position_ir" OptionActionMatchCoercionPositionIr.
