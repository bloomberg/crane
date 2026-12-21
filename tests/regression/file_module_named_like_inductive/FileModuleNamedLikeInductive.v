(** Crane bug, found adding a sorter to qedb (its [Backend/Scalar.v] used
    the inductive [scalar] of [IR/Syntax.v]): a file module named like an
    inductive of another file ([Scalar] and [scalar]) has its struct
    written as one with the inductive, [Scalar::scalar], where the inductive
    is written, and so ahead of [using reg = ...;], which the module's
    [load] returns: [error: unknown type name 'reg'].  Two relatives: a
    file module named like a record ([Point] and [point]) was planned to
    hold the record, which is written with no wrapper ("planned but not
    printed" anomaly), and [Cell.get : cell -> idx], [idx] an alias of the
    file module [Cell], was made a method of [cell] naming [idx] ahead of
    its declaration.

    Fixed: a wrapper module whose declarations name an alias written after
    the inductive gives way and is written as a struct of its own,
    [Scalar_Mod] ([Core_plan.Structure.give_way_to_late_aliases]); a record
    is never in a wrapper struct ([Unit_plan.Cpp_state.in_unmerged_wrapper]);
    and a function naming an alias of its own wrapper module is not made a
    method ([Core_plan.Method_registry.register_methods_for_epon]). *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From CraneTestsRegression.file_module_named_like_inductive Require Import FileModuleNamedLikeInductiveTypes Scalar Point Cell.

Module FileModuleNamedLikeInductive.
Definition use (s : scalar) : reg := load s.
Definition m : nat := use (SCol 3).
Definition n : nat := getx {| px := 4; py := 5 |} + sum 1 2 + get (Cell 6).
End FileModuleNamedLikeInductive.

Crane Extraction "file_module_named_like_inductive" FileModuleNamedLikeInductive.
