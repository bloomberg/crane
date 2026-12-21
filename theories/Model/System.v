(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   One [world] with the worlds of all the effects in it, for a program that has
   several: whichever they are, its specification is a [spec] on this one.
   Each model is imported where its rules are wanted; here they are only
   gathered.

   An event does to its part what its own model says, and leaves the others
   alone.  [spec_at] ([Model/Spec.v]) goes to that part, where the rules and
   theorems of the effect apply:

<<
   apply spec_bind, (spec_at console), spec_get_line.
>>

   [ST] is not in it, a store being of the types a program picks.  A program
   with both runs in [mem V * world].

   Not extracted.
*)
From Crane Require Import Effect.IO Effect.Clock Effect.Thread Effect.Env Effect.Args.
From Crane Require Import Effect.File Effect.Dir Effect.Path Effect.TempFile Effect.Net Effect.Random.
From Crane Require Export Model.Spec.
From Crane Require Model.Dir Model.Console Model.Clock Model.Env Model.Args Model.File Model.Net Model.Random.

Record world : Type := {
  console : Model.Console.world;
  clock : Model.Clock.world;
  environment : Model.Env.world;
  command_line : Model.Args.world;
  disk : Model.File.world;
  network : Model.Net.world;
  chance : Model.Random.world
}.

(** * Its parts *)

#[export] Instance console_part : Part console.
Proof.
  refine {| put := fun v w =>
    {| console := v; clock := clock w; environment := environment w; command_line := command_line w; disk := disk w; network := network w; chance := chance w |} |};
    try reflexivity; now intros [].
Defined.
#[export] Instance clock_part : Part clock.
Proof.
  refine {| put := fun v w =>
    {| console := console w; clock := v; environment := environment w; command_line := command_line w; disk := disk w; network := network w; chance := chance w |} |};
    try reflexivity; now intros [].
Defined.
#[export] Instance environment_part : Part environment.
Proof.
  refine {| put := fun v w =>
    {| console := console w; clock := clock w; environment := v; command_line := command_line w; disk := disk w; network := network w; chance := chance w |} |};
    try reflexivity; now intros [].
Defined.
#[export] Instance command_line_part : Part command_line.
Proof.
  refine {| put := fun v w =>
    {| console := console w; clock := clock w; environment := environment w; command_line := v; disk := disk w; network := network w; chance := chance w |} |};
    try reflexivity; now intros [].
Defined.
#[export] Instance disk_part : Part disk.
Proof.
  refine {| put := fun v w =>
    {| console := console w; clock := clock w; environment := environment w; command_line := command_line w; disk := v; network := network w; chance := chance w |} |};
    try reflexivity; now intros [].
Defined.
#[export] Instance network_part : Part network.
Proof.
  refine {| put := fun v w =>
    {| console := console w; clock := clock w; environment := environment w; command_line := command_line w; disk := disk w; network := v; chance := chance w |} |};
    try reflexivity; now intros [].
Defined.
#[export] Instance chance_part : Part chance.
Proof.
  refine {| put := fun v w =>
    {| console := console w; clock := clock w; environment := environment w; command_line := command_line w; disk := disk w; network := network w; chance := v |} |};
    try reflexivity; now intros [].
Defined.

(** * Its events *)

#[export] Instance system_consoleE : Modelled world consoleE := at_part console Model.Console.consoleE_model.
#[export] Instance system_clockE : Modelled world clockE := at_part clock Model.Clock.clockE_model.
#[export] Instance system_threadE : Modelled world threadE := at_part clock Model.Clock.threadE_model.
#[export] Instance system_envE : Modelled world envE := at_part environment Model.Env.envE_model.
#[export] Instance system_argsE : Modelled world argsE := at_part command_line Model.Args.argsE_model.
#[export] Instance system_fileE : Modelled world fileE := at_part disk Model.File.fileE_model.
#[export] Instance system_fileHandleE : Modelled world fileHandleE := at_part disk Model.File.fileHandleE_model.
#[export] Instance system_fileSystemE : Modelled world fileSystemE := at_part disk Model.File.fileSystemE_model.
#[export] Instance system_dirE : Modelled world dirE := at_part disk Model.Dir.dirE_model.
#[export] Instance system_pathE : Modelled world pathE := at_part disk Model.Dir.pathE_model.
#[export] Instance system_tempFileE : Modelled world tempFileE := at_part disk Model.Dir.tempFileE_model.
#[export] Instance system_networkE : Modelled world networkE := at_part network Model.Net.networkE_model.
#[export] Instance system_randomE : Modelled world randomE := at_part chance Model.Random.randomE_model.
