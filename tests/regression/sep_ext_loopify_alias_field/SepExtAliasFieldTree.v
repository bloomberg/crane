(** A tree carrying operators through the alias only; see [SepExtLoopifyAliasField]. *)
From CraneTestsRegression.sep_ext_loopify_alias_field Require Import SepExtAliasFieldOps.
Inductive tree := Leaf | Node : opa -> box opa -> tree -> tree -> tree.
