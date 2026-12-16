(** Crane bug (qedb arch-p11, Cli.Translate.table_not_null): a local
    fixpoint inside a Definition whose list argument has a [Definition]
    alias type ([schema := list column_def]) and whose accumulator index
    is a [nat].  Expected: [not_null m] is the list of negated
    [column_nullable] flags, [false; true] for the table below.  Actual:
    the generated loop converts its argument with
    [crane::any_cast<Datatypes::List<crane::obj>>(cs)] although [cs] is a
    [List<column_def>], so it throws std::bad_any_cast at run time. *)
From Crane Require Import Mapping.NatInt.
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
