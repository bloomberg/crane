(** Crane bug: compile error, "no matching function for call to 'pick'".  A
    polymorphic function is given actions that answer a function.  Each is
    erased, where the parameter is a [crane::fn] whose type is written out:
      pick<crane::fn<crane::fn<uint64_t(uint64_t)>(std::monostate)>>(true,
          crane::obj(crane_erase_fn([](std::monostate) { .. })), ..)
    Actions answering a [nat] compile.
    Found by cranefuzz round 58 (FZ_EFFX).
    Expected: compiles; [t] prints "a" and answers 4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ActionAnsweringFunctionPolymorphicChoice.
Definition pick {A : Type} (c : bool) (x y : A) : A := if c then x else y.

Definition t : itree ioE nat :=
  f <- pick true (print "a" ;; Ret (fun x : nat => x + 1)) (Ret (fun _ => 1)) ;;
  Ret (f 3).
End ActionAnsweringFunctionPolymorphicChoice.

Crane Extraction "action_answering_function_polymorphic_choice" ActionAnsweringFunctionPolymorphicChoice.
