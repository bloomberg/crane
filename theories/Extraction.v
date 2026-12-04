(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Main entry point for the Crane extraction plugin.

   Importing this module loads the plugin and makes the [Crane Extraction]
   vernacular commands available. Most user files should begin with:
   [From Crane Require Extraction.]
*)
Declare ML Module "rocq-crane.plugin".

(** The digests of the C++ runtime headers, of the plugin and of the Loopify
    census log: a file that loads Crane depends on all three, so an image
    [Crane Bake] computed from old headers is rebuilt
    (src/driver/bake_inputs.ml), every extraction when the plugin changes, and
    every extraction a census runs (scripts/loopify-census.sh). *)
Require Crane.RuntimeHeaders.
Require Crane.PluginBuild.
Require Crane.LoopifyCensus.
