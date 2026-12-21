(** Regression: a recursive function whose body applies a local fixpoint
    [any] that calls back into the outer function (qedb's LIKE matcher,
    [Contracts/Operators.v]'s [like_bytes]) is loopified to one frame stack
    adopting [any] as a second entry.  [any]'s own call ended a branch of a
    match that was an argument of [||]: Normalize bound the match to a
    temporary but, the body of a local fixpoint having no known type, did
    not copy what follows into its branches, so the call stayed in a lambda
    invoked in place, where no frame resumes after it, and the machine left
    it calling [_adopted_any], which nothing declares.  Normalize now reads
    a lambda's and a local fixpoint's body at the type it returns, so the
    call is let-bound in the branch and the machine pushes a frame for it;
    a fixpoint whose call still runs in a lambda invoked in place is not
    adopted, and a machine leaving such a call is not made.  [matches2]
    calls [any] twice. *)
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope bool_scope.

Module LoopifyLocalFixInFrame.

Fixpoint matches (p t : list nat) : bool :=
  match p with
  | [] => match t with [] => true | _ => false end
  | _ :: rest =>
      (fix any (t : list nat) : bool :=
         matches rest t || match t with [] => false | _ :: t1 => any t1 end) t
  end.
Definition m : bool := matches [0] [1; 2].

Fixpoint matches2 (p t : list nat) : bool :=
  match p with
  | [] => match t with [] => true | _ => false end
  | _ :: rest =>
      (fix any (t : list nat) : bool :=
         matches2 rest t || match t with [] => false | _ :: t1 => any t1 || any t1 end) t
  end.
Definition m2 : bool := matches2 [0] [1; 2].
Definition m3 : bool := matches2 [] [1].

End LoopifyLocalFixInFrame.

Set Crane Loopify.
Crane Extraction "loopify_local_fix_in_frame" LoopifyLocalFixInFrame.
