(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   One [world] with the worlds of all the effects in it, for a program that has
   several: whichever they are, its specification is a [spec] on this one.
   Each model is imported where its rules are wanted; here they are only
   gathered.

   An event does to its part what its own model says, and leaves the others
   alone.  [spec_at] ([Spec.v]) goes to that part, where the rules and
   theorems of the effect apply:

<<
   apply spec_bind, (spec_at console), spec_get_line.
>>

   [ST] is not in it, a store being of the types a program picks.  A program
   with both runs in [mem V * world].

   Not extracted.
*)
From Crane Require Import Monads.IODefs Monads.ClockDefs Monads.ThreadDefs Monads.EnvDefs Monads.ArgsDefs.
From Crane Require Import Monads.FileDefs Monads.DirDefs Monads.PathDefs Monads.TempFileDefs Monads.NetDefs Monads.RandomDefs.
From Crane Require Export Monads.Spec.
From Crane Require Monads.DirModel Monads.ConsoleModel Monads.ClockModel Monads.EnvModel Monads.ArgsModel Monads.FileModel Monads.NetModel Monads.RandomModel.

Record world : Type := {
  console : ConsoleModel.world;
  clock : ClockModel.world;
  environment : EnvModel.world;
  command_line : ArgsModel.world;
  disk : FileModel.world;
  network : NetModel.world;
  chance : RandomModel.world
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

#[export] Instance system_consoleE : Modelled world consoleE := at_part console ConsoleModel.consoleE_model.
#[export] Instance system_clockE : Modelled world clockE := at_part clock ClockModel.clockE_model.
#[export] Instance system_threadE : Modelled world threadE := at_part clock ClockModel.threadE_model.
#[export] Instance system_envE : Modelled world envE := at_part environment EnvModel.envE_model.
#[export] Instance system_argsE : Modelled world argsE := at_part command_line ArgsModel.argsE_model.
#[export] Instance system_fileE : Modelled world fileE := at_part disk FileModel.fileE_model.
#[export] Instance system_fileHandleE : Modelled world fileHandleE := at_part disk FileModel.fileHandleE_model.
#[export] Instance system_fileSystemE : Modelled world fileSystemE := at_part disk FileModel.fileSystemE_model.
#[export] Instance system_dirE : Modelled world dirE := at_part disk DirModel.dirE_model.
#[export] Instance system_pathE : Modelled world pathE := at_part disk DirModel.pathE_model.
#[export] Instance system_tempFileE : Modelled world tempFileE := at_part disk DirModel.tempFileE_model.
#[export] Instance system_networkE : Modelled world networkE := at_part network NetModel.networkE_model.
#[export] Instance system_randomE : Modelled world randomE := at_part chance RandomModel.randomE_model.
