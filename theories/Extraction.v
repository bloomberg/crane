(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Main entry point for the Crane extraction plugin.

   Importing this module loads the plugin and makes the [Crane Extraction]
   vernacular commands available. Most user files should begin with:
   [From Crane Require Extraction.]
*)
Declare ML Module "rocq-crane.plugin".

(** What performing a suspended action passes it
    (src/core_passes/suspended_actions.ml).  A type of Crane's own, so that no
    [unit -> itree E A] a program writes is taken for an action Crane
    suspended; no C++ writes it. *)
Variant suspension : Set := perform.
Register suspension as crane.suspension.type.
Register perform as crane.suspension.perform.

(** The digests of the C++ runtime headers, of the plugin and of the Loopify
    census log: a file that loads Crane depends on all three, so an image
    [Crane Bake] computed from old headers is rebuilt
    (src/driver/bake_inputs.ml), every extraction when the plugin changes, and
    every extraction a census runs (scripts/loopify-census.sh). *)
Require Crane.RuntimeHeaders.
Require Crane.PluginBuild.
Require Crane.LoopifyCensus.
