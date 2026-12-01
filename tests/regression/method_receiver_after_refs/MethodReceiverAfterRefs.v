(** A function generic in an [ST.Refs] [R] before the record it takes is
    generated as a method of the record; a call to it from another such
    method took the wrong argument as its receiver: [slot t k] called
    [slot] on [k], passing the record.  The receiver's position among the
    C++ arguments counted the dropped [R]; it now skips every binder a
    declaration drops.  Expected: 7. *)

From Crane Require Import Extraction Mapping.NatInt Monads.ITree.
From Crane Require Monads.ST.
From ITree Require Import ITree.

Module MethodReceiverAfterRefs.

Module Tab.

(** A key function and a counter. *)
Record Tab (R : ST.Refs) (K : Type) := mk_tab {
  key_of : K -> nat;
  cell : @ST.ref R nat
}.
Arguments mk_tab {R K} key_of cell.
Arguments key_of {R K} t.
Arguments cell {R K} t.

Notation V := (fun _ : nat => nat).

(** The number of [k]. *)
Definition slot {R K} (t : Tab R K) (k : K) : nat := key_of t k.

(** Add the number of [k] to the counter. *)
Definition bump {R K} (t : Tab R K) (k : K) : itree (ST.Event R V) unit :=
  v <- ST.read_ref (cell t) ;;
  ST.write_ref (cell t) (v + slot t k).

(** The counter. *)
Definition count {R K} (t : Tab R K) : itree (ST.Event R V) nat :=
  ST.read_ref (cell t).

(** A table numbering keys by [f], its counter at [0]. *)
Definition make {R K} (f : K -> nat) : itree (ST.Event R V) (Tab R K) :=
  c <- ST.new_ref 0 ;;
  Ret (mk_tab f c).

End Tab.

End MethodReceiverAfterRefs.

Crane Extraction "method_receiver_after_refs" MethodReceiverAfterRefs.
