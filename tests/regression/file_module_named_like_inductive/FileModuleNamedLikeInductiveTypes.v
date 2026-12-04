(** The types of [file_module_named_like_inductive]: inductives [scalar] and
    [cell], a record [point] and an alias [reg]. *)
Inductive scalar := SCol : nat -> scalar.
Definition reg := nat.
Record point := { px : nat ; py : nat }.
Inductive cell := Cell : nat -> cell.
