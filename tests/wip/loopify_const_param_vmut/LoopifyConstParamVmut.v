(** Crane bug: under [Set Crane Loopify], [refs] below extracts to
      List<std::string> refs(const LoopifyConstParamVmut::expr &e) {
        ...
        if (std::holds_alternative<...::Col>(e.v_mut())) {
          auto &[r] = std::get<...::Col>(e.v_mut());
          return List<std::string>::cons(std::move(r), ...);
    [v_mut()] on a const reference parameter, so it does not compile.
    Needs all three: a field type that is not trivially copied
    ([PrimString.string]; with [nat] the code uses [e.v()]); two branches
    calling the local fixpoint [all], one of them also calling [refs]
    directly ([Inn]).  Dropping the [Fn] branch, or the [refs a] in [Inn],
    or returning [[]] for [Col], gives [e.v()] and compiles.
    Seen with the plugin at 2cfb667d6 (qedb's Typed/Resolve.v expr_refs).
    At 42d11f33f extraction stops instead: "Crane IR check (control
    lowering): a loop the plan commits to was left as generated (a call
    entering the local fixpoint all survived the transform, where no
    frame resumes after it): ...refs".
    Expected: compiles; [refs t] is ["a"; "b"; "c"]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt.
From Corelib Require Import PrimString.
From Stdlib Require Import List.
Import ListNotations.

Module LoopifyConstParamVmut.

Inductive expr :=
| Col : PrimString.string -> expr
| Lit : expr
| Fn : nat -> list expr -> expr
| Inn : expr -> list expr -> expr.

Fixpoint refs (e : expr) : list PrimString.string :=
  let fix all (xs : list expr) : list PrimString.string :=
    match xs with [] => [] | x :: tl => refs x ++ all tl end in
  match e with
  | Col r => [r]
  | Fn _ xs => all xs
  | Inn a ys => refs a ++ all ys
  | _ => []
  end.

Definition t : expr := Inn (Col "a"%pstring) [Fn 0 [Col "b"%pstring; Lit]; Col "c"%pstring].

End LoopifyConstParamVmut.

Set Crane Loopify.
Crane Extraction "loopify_const_param_vmut" LoopifyConstParamVmut.
