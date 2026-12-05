(** An instruction carrying operators through the alias only; see [SepExtLoopifyAliasField]. *)
From CraneTestsRegression.sep_ext_loopify_alias_field Require Import SepExtAliasFieldOps.
Inductive instr := IA : opa -> box opa -> instr.
