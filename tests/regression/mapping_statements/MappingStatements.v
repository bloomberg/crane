(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Mappings performed by statements, at each place their value goes: a
    variable, a result, nothing, and the inside of an expression; with
    locals named as the function's own variables are, and arguments that
    are computed. *)
From Stdlib Require Import List.
From Stdlib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO Mapping.Std.Dir Mapping.Std.Env Mapping.Std.Path.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.

Module MappingStatements.
  Import PStringNotations ListNotations Crane.Cpp.
  Local Open Scope pstring_scope.

  (** A body with a branch that returns on each side, and one that mentions
      its arguments after other statements, twice and out of order. *)
  Axiom pick : bool -> nat -> nat -> nat.
  Axiom checked : nat -> nat.

  #[global] Instance pick_mapping : OperationMapping (Ref (@pick)) :=
    effect_cpp [] ["c"; "x"; "y"] (Statements
         [Bind "sum" (Binop (Add Unchecked) (Arg "y") (Arg "x"));
          If (Arg "c")
            [Return (Binop (Add Unchecked) (Var "sum") (Arg "x"))]
            [Block [Bind "file" (Var "sum"); Return (Var "file")]]]).

  #[global] Instance checked_mapping : OperationMapping (Ref (@checked)) :=
    effect_cpp ["stdexcept"] ["n"] (Statements
         [If (Binop Greater (Arg "n") (lit 100)) [Throw (Name "std::out_of_range") [StringLit "too large"]] [];
          Return (Arg "n")]).

  Definition declared (c : bool) (x y : nat) : nat :=
    let sum := pick c x y in sum + sum.
  Definition returned (c : bool) (x y : nat) : nat := pick c x y.
  Definition nested (c : bool) (sum file : nat) : nat := S (pick c (sum + 1) (file * 2)) + checked sum.
  Definition twice (n : nat) : nat :=
    let a := checked n in
    let b := checked (n + 1) in
    a * b.
  Definition in_match (n : nat) : nat :=
    let m := match n with O => checked 7 | S k => pick true k k end in m + m.

  Import ITreeNotations.
  Local Open Scope itree_scope.

  (** Written, appended, and read back, where [file], [contents] and [ec]
      are the program's names. *)
  Definition round_trip (dir file : string) : itree (ioE) string :=
    let path := cat dir file in
    write_file path "one";;
    append_file path " two";;
    contents <- read path;;
    ec <- file_exists path;;
    remove_file path;;
    gone <- file_exists path;;
    Ret (if ec then if gone then "still there" else contents else "missing").

  (** The value of a body used only as an argument, and not at all. *)
  Definition echo (path : string) : itree ioE unit :=
    read path;;
    file_exists path;;
    s <- read (cat path "x");;
    print_endline s.

  Definition find_env (name : string) : itree envE (option string) :=
    value <- get_env name;;
    Ret value.

  Definition listed (d : string) : itree dirE (list string) :=
    ok <- create_directory (cat d "/sub");;
    entries <- list_directory d;;
    gone <- remove_directory (cat d "/sub");;
    Ret (if ok then if gone then entries else nil else nil).

  Definition resolve (p : string) : itree pathE string :=
    dir <- is_directory p;;
    if dir then canonical p else Ret "none".

  (** A path received as a view, of which the file is given a string. *)
  Definition viewed (path : string) : itree ioE string :=
    if (match PrimString.compare path "" with Eq => true | _ => false end) then Ret "empty" else read path.
  Definition twice_viewed (path : string) : itree ioE unit :=
    a <- viewed (cat path ".a");;
    b <- viewed path;;
    write_file path (cat a b).

  (** The events themselves. *)
  Definition event_env (name : string) : itree envE (option string) := embed (GetEnv name).
  Definition event_exists (path : string) : itree fileE bool := embed (FileExists path).
  Definition event_write (path : string) : itree fileE unit := embed (WriteFile path path).
End MappingStatements.

Crane Extraction "mapping_statements" MappingStatements.
