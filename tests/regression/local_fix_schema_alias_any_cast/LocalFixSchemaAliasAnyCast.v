(** A local fixpoint inside a Definition (qedb arch-p11,
    Cli.Translate.table_not_null) whose list argument is annotated with a
    [Definition] alias type ([schema := list column_def]) and whose
    accumulator index is a [nat].  The annotation is unfolded before it
    types the binder, so the match on the argument reads the list it is
    and opens no box: [not_null sample] is the list of negated
    [column_nullable] flags, [false; true]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Module LocalFixSchemaAliasAnyCast.
Record column_def := { column_name : nat; column_nullable : bool }.
Definition schema := list column_def.
Record table_meta := { table_id_of : nat; table_schema_of : schema }.
Definition not_null (m : table_meta) : list bool :=
  let fix go (j : nat) (cs : schema) : list bool :=
    match cs with
    | [] => []
    | c :: tl => andb (negb (column_nullable c)) (Nat.leb 0 j) :: go (S j) tl
    end in
  go 0 (table_schema_of m).
Definition sample : table_meta :=
  {| table_id_of := 7;
     table_schema_of := [{| column_name := 1; column_nullable := true |};
                         {| column_name := 2; column_nullable := false |}] |}.
End LocalFixSchemaAliasAnyCast.
Crane Extraction "local_fix_schema_alias_any_cast" LocalFixSchemaAliasAnyCast.
