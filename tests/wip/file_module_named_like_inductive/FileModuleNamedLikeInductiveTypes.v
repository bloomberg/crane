(** The types of [file_module_named_like_inductive]: an inductive [scalar]
    and an alias [reg]. *)
Inductive scalar := SCol : nat -> scalar.
Definition reg := nat.
