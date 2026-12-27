(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Erased ITree extraction mode.

   In this mode (the default), [itree E R] extracts to just [R] — the
   monadic wrapper is completely erased. [bind] becomes sequential
   statements and [Ret] disappears. Effect events are dispatched via
   inline customs on the smart constructors.

   Re-exports [ITreeBase.v] (shared library erasure directives) and adds
   the erased-mode-specific directives.
*)
From Crane Require Extraction.
From Crane Require Export Monad.ITreeBase.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
From ITree Require Events.State.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** Erased mode: [itree E R] is its result type [R], and [go] is the identity. *)
#[export] Instance itree_mapping (E : Type -> Type) (R : Type) : TypeMapping (itree E R) :=
  {| type_headers := [];
     type_cpp := Crane.Cpp.SourceType R;
     type_components := [];
     type_copy := UnknownCopy;
     type_access := ReadOnlyValue ReadByConstReference;
     type_views := NoViews (itree E R);
     type_interface := AlgebraicInterface [event (Ref (@go E R)) "%a0"];
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}.
(** Tree nodes are erased too: [RetF] and [TauF]
    are their argument; [VisF] has no C++. *)
#[export] Instance itreeF_mapping (E : Type -> Type) (R T : Type) : TypeMapping (itreeF E R T) :=
  event_family []
    [event (Ref (@RetF E R T)) "%a0"; event (Ref (@TauF E R T)) "%a0"; event (Ref (@VisF E R T)) ""].
(** An erased tree has performed its events where they were written, so
    nothing is left of it to look at, nor to give its events another meaning:
    what looks at a tree, interprets one, or joins handlers for one to be
    interpreted by, is refused.  A handler by itself is a function like any
    other. *)
Definition no_tree : PrimString.string :=
  "but Monad.ITree runs events where they are written, so there is no tree to inspect or interpret. Use Monad.ITreeReified.".
#[export] Instance observe_mapping : OperationMapping (Ref (@observe)) := unsupported no_tree.
#[export] Instance interp_mapping : OperationMapping (Ref (@interp)) := unsupported no_tree.
#[export] Instance interp_state_mapping : OperationMapping (Ref (@ITree.Events.State.interp_state)) := unsupported no_tree.
#[export] Instance interp_mrec_mapping : OperationMapping (Ref (@ITree.Interp.Recursion.interp_mrec)) := unsupported no_tree.
#[export] Instance mrec_mapping : OperationMapping (Ref (@ITree.Interp.Recursion.mrec)) := unsupported no_tree.
(** At functions ([Fun], [ktree]) [case_] is reduced to the match it is; what
    is left joins handlers. *)
#[export] Instance case_handlers_mapping : OperationMapping (Ref (@ITree.Basics.CategoryOps.case_)) := unsupported no_tree.

(** An event is performed where it is written, so the trigger around it has
    nothing left to say.  Reified mode keeps the [Vis] node and so gives
    [trigger] a spelling of its own; that is why this lives here rather than
    in [ITreeBase.v]. *)
#[export] Instance trigger_mapping : OperationMapping (Ref (@ITree.trigger)) := pass_through [] "e" [].
(** An erased tree is its result, its events already performed where they
    were written, so relabelling them is the identity. *)
#[export] Instance translate_mapping : OperationMapping (Ref (@translate)) :=
  pass_through ["h"] "t" [].

(** An erased tree is its result, so mapping [f] over it is applying [f] to
    that result.  Reified mode keeps [ITree.map] skipped. *)
#[export] Instance map_mapping : OperationMapping (Ref (@ITree.map)) :=
  effect_cpp [] ["f"; "t"] (Expr "%arg(f)(%arg(t))").
(** [ITree.ignore t] performs [t] and drops its result. *)
#[export] Instance ignore_mapping : OperationMapping (Ref (@ITree.ignore)) :=
  effect_cpp [] ["t"] (Statements [Do (Call "static_cast<void>" [] [Arg "t"])]).

(** [ITree.forever t] performs [t] again and again, and never answers. *)
#[export] Instance forever_mapping : OperationMapping (Ref (@ITree.forever)) :=
  {| operation_headers := [];
     operation_cpp := Statements [While (BoolLit true) [Do (Invoke (Arg "t") [])]];
     operation_contract := EffectfulOperation (uses Perform ["t"]) ReturnValue [] |}.

(** [ITree.cat k h] runs [k], then [h] on its answer; [ITree.subst k t] runs
    [t], then [k]. *)
#[export] Instance cat_mapping : OperationMapping (Ref (@ITree.cat)) :=
  effect_cpp [] ["k"; "h"; "t"] (Structured (Invoke (Arg "h") [Invoke (Arg "k") [Arg "t"]])).
#[export] Instance subst_mapping : OperationMapping (Ref (@ITree.subst)) :=
  effect_cpp [] ["k"; "u"] (Structured (Invoke (Arg "k") [Arg "u"])).
(** A generic definition over a [Monad] is given a dictionary, and its carrier
    is what the definition passes around before running it: a suspended action,
    [crane::fn<A()>], which the use site runs. *)
#[export] Instance Functor_itree_mapping : OperationMapping (Ref (@Functor_itree)) :=
  dictionary ["crane_action.h"] [] "Functor_action<%t0>".
#[export] Instance Monad_itree_mapping : OperationMapping (Ref (@Monad_itree)) :=
  dictionary ["crane_action.h"] [] "Monad_action<%t0>".
#[export] Instance MonadIter_itree_mapping : OperationMapping (Ref (@MonadIter_itree)) :=
  dictionary ["crane_action.h"] ["step"; "init"] "MonadIter_action<%t0>".
(** The ITree library defines [Ret] as a [Notation]. We shadow it with
    a [Definition] so Crane's monad registration can reference it as a
    global. Users still write [Ret x] — the Definition has the same
    behavior as the Notation it shadows. *)
Definition Ret {E : Type -> Type} {R : Type} (x : R) : itree E R := Ret x.

(** [itree] is a monad whose computations extract to their result type ([%t1]). *)
Crane Extract Monad itree [ bind := ITree.bind , ret := Ret ] => "%t1".

(** ITree's general recursion, [rec body a]: each [call x] of the body is a
    recursive call, answered by running the body on [x].  An erased tree
    performs its events where it is written, so the body is run with its
    handler on a stack ([crane_fn.h]) and a call invokes the innermost
    handler of its types.  The recursion is C++ recursion: as deep as the
    nesting of calls. *)
#[export] Instance rec_mapping : OperationMapping (Ref (@ITree.Interp.Recursion.rec)) :=
  effect_cpp ["crane_fn.h"] ["body"; "a"]
    (Structured (Call "crane::rec" [TypeParameter "A"; TypeParameter "B"] [Arg "body"; Arg "a"])).
(** [call] is [crane::rec_call]: run the
    innermost [rec] handler of its types on [a]. *)
#[export] Instance call_mapping : OperationMapping (Ref (@ITree.Interp.Recursion.call)) :=
  effect_cpp ["crane_fn.h"] ["a"]
    (Structured (Call "crane::rec_call" [TypeParameter "A"; TypeParameter "B"] [Arg "a"])).
(** [callE]'s one event is a recursive call, however it is triggered. *)
#[export] Instance callE_mapping (A B T : Type) : TypeMapping (ITree.Interp.Recursion.callE A B T) :=
  event_family ["crane_fn.h"] [event (Ref (@ITree.Interp.Recursion.Call A B)) "crane::rec_call<%t0, %t1>(%a0)"].
