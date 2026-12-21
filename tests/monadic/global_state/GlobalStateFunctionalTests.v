(** The programs of [GlobalStateExamples] in [ST]'s model: a reference
    program simplified to its result, Fibonacci computed and proved equal
    to the pure definition, and a name printed by a program that mixes the
    store with the console. *)

From Stdlib Require Import
  Arith.PeanoNat
  Lia
  List
  PrimString
  PString
  Uint63
.

From ExtLib Require Import
  Structures.Functor
  Structures.Monad
.

From ITree Require Import
  Events.Exception
  ITree
  ITreeFacts
.

From Crane Require Monads.ST Monads.ConsoleModel.
From Crane Require Import
  Mapping.NatInt
  Monads.Error
  Monads.IO
  Monads.ITree
  Monads.MonadFacts
  Monads.STFacts
  Monads.STSpec
  Utils.HMap
.

From Corelib Require Derive.
From CraneTestsMonadic.global_state Require Import GlobalStateExamples.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

(** Nats only for these examples. *)
Notation V := (fun _ : nat => nat).

(** [tree_simp_nat] reads back what it wrote: its run is a value, found
    by rewriting one event at a time ([STFacts]). *)
Derive tree_simplified
  in (ST.run_global (E := exceptE Err) (fun R => tree_simp_nat (R := R)) ≈ tree_simplified)
  as tree_simplification.
Proof.
  rewrite run_global_run. unfold ST.run, tree_simp_nat.
  rewrite interp_bind. cbn [ST.new_ref ST.read_ref ST.code_ok ST.code ST.code_const].
  rewrite interp_trigger. cbn. setoid_rewrite bind_ret_l. cbn.
  rewrite interp_trigger. cbn. setoid_rewrite map_ret. cbn.
  subst tree_simplified. reflexivity.
Qed.

(** The simplified program is [Ret 5]. *)
Lemma tree_simplified_ret : tree_simplified = Ret 5.
Proof. reflexivity. Qed.

(** [fib_Glob 10] computes to [55] in the model. *)
Lemma fib_10 :
  burn 100 (ST.run_global (E := exceptE Err) (fun R => fib_Glob (R := R) 10)) = Ret 55.
Proof. vm_compute. reflexivity. Qed.

(** [k] steps of [(a, b) := (b, a + b)], returning [a]. *)
Fixpoint fib_seq (a b k : nat) : nat :=
  match k with
  | 0 => a
  | Datatypes.S k' => fib_seq b (a + b) k'
  end.

(** [fib_seq] is linear in its two seeds. *)
Lemma fib_seq_add : forall n a b c d,
  fib_seq a b n + fib_seq c d n = fib_seq (a + c) (b + d) n.
Proof. induction n; intros; simpl; [lia | rewrite IHn; f_equal; lia]. Qed.

(** The doubly recursive definition is the iteration from [(0, 1)]. *)
Lemma fib_fun_eq_seq : forall n, fib_fun n = fib_seq 0 1 n.
Proof.
  enough (forall n, fib_fun n = fib_seq 0 1 n
                    /\ fib_fun (Datatypes.S n) = fib_seq 0 1 (Datatypes.S n))
    as H by (intro n; exact (proj1 (H n))).
  induction n as [|n [IH1 IH2]]; [split; reflexivity |].
  split; [exact IH2 |].
  change (fib_fun (Datatypes.S (Datatypes.S n))) with (fib_fun (Datatypes.S n) + fib_fun n).
  rewrite IH1, IH2. apply (fib_seq_add n 1 1 0 1).
Qed.

(** [fib_loop] computes [fib_seq] when [x] and [y] are different
    locations, holding [a] and [b]. *)
Lemma fib_loop_spec :
  forall k (a b : nat) (m : ST.mem V) (x y : nat),
  x <> y -> read_at x m = Some a -> read_at y m = Some b ->
  spec (fib_loop (R := ST.model_refs) k x y) m
    (fun _ r => r = fib_seq a b k).
Proof.
  induction k as [|k IH]; intros a b m x y Hxy hx hy; cbn [fib_loop].
  - eapply read_ref; [ exact hx | reflexivity ].
  - apply spec_bind. eapply read_ref; [ exact hx |]. cbv beta.
    apply spec_bind. eapply read_ref; [ exact hy |]. cbv beta.
    apply spec_bind, write_ref. cbv beta.
    apply spec_bind, write_ref. cbv beta.
    apply IH; [ exact Hxy | | ].
    + rewrite read_at_write_at_ne by exact Hxy. apply read_at_write_at_eq.
    + apply read_at_write_at_eq.
Qed.

(** The store program computes the pure Fibonacci function. *)
Lemma fib_Glob_eq_fib_fun : forall (n : nat),
    Ret (fib_fun n) ≈ ST.run_global (fun R => fib_Glob (R := R) n).
Proof.
  intros n. rewrite run_global_run.
  destruct (run (fun R => fib_Glob (R := R) n) (fun r => r = fib_fun n))
    as (r & Hrun & ->); [| symmetry; exact Hrun ].
  unfold fib_Glob. destruct (Nat.ltb_spec n 2) as [Hn | Hn].
  - apply spec_ret. destruct n as [|[|n]]; [ reflexivity | reflexivity | lia ].
  - apply spec_bind, new_ref. cbv beta.
    apply spec_bind, new_ref. cbv beta.
    set (m1 := write_at _ 0 _).
    (* the second location is past the first, which is in use *)
    assert (Hfresh : ST.fresh (V := V) HMap.empty <> ST.fresh m1).
    { intros Heq. assert (Hin : read_at (V := V) (ST.fresh HMap.empty) m1 = Some 0)
        by apply read_at_write_at_eq.
      rewrite Heq, read_at_fresh in Hin by lia. discriminate. }
    eapply spec_weaken; [| apply fib_loop_spec; [ exact Hfresh | | ] ].
    + intros _ r ->. symmetry. apply fib_fun_eq_seq.
    + rewrite read_at_write_at_ne by exact Hfresh. apply read_at_write_at_eq.
    + apply read_at_write_at_eq.
Qed.

(** The name [gensym_io] makes from a new counter. *)
Definition g0 : string := PrimString.cat "g" (string_of_nat 0).

(** Store and console together: in the model the store events are gone
    and the console event stays, so one name from a new counter is
    printing [g0] and returning it. *)
Lemma gensym_io_model :
  ST.run_global (E := consoleE +' exceptE Err)
    (fun R => ctr <- start_counter (R := R);; gensym_io (R := R) ctr "g")
  ≈ (print_endline g0;; Ret g0).
Proof.
  rewrite run_global_run. unfold ST.run, gensym_io, start_counter, counter_next.
  unfold Crane.Monads.ITree.Ret, g0.
  rewrite interp_bind. cbn [ST.new_ref ST.read_ref ST.write_ref ST.code_ok ST.code ST.code_const].
  rewrite interp_trigger. cbn. setoid_rewrite bind_ret_l.
  rewrite interp_bind, interp_bind, interp_trigger. cbn. setoid_rewrite bind_ret_l.
  rewrite interp_bind, interp_trigger. cbn. setoid_rewrite bind_ret_l.
  rewrite interp_ret. setoid_rewrite bind_ret_l. cbn.
  rewrite interp_bind. unfold print_endline, embed, Embeddable_itree, trigger.
  (* the console event is the right summand of the program's effects *)
  change (@subevent consoleE (ST.stE ST.model_refs V +' (consoleE +' exceptE Err)) _ unit
            (PrintEndline ?s))
    with (@inr1 (ST.stE ST.model_refs V) (consoleE +' exceptE Err) unit
            (inl1 (PrintEndline s))).
  rewrite interp_vis_inr.
  unfold ITree.map. rewrite !bind_vis. apply eqit_Vis. intros [].
  (* the store's [Ret]s are Crane's [Ret], unfolded before each rewrite *)
  rewrite tau_eutt, interp_ret, !bind_ret_l. unfold Crane.Monads.ITree.Ret.
  rewrite bind_bind, bind_ret_l. cbn [fst snd].
  rewrite interp_ret. unfold Crane.Monads.ITree.Ret.
  rewrite bind_ret_l. reflexivity.
Qed.

(** [gensyms_io] in the world of a store and a console: for every prefix and
    number, it returns the names in order, and has printed each on a line. *)
Module Console.
Import ConsoleModel.

Definition names (prefix : string) (n : nat) : list string :=
  List.map (fun i => PrimString.cat prefix (string_of_nat i)) (seq 0 n).
Definition line (s : string) : bytes := to_list s ++ [10%uint63].

Lemma names_S prefix n : names prefix (S n) = names prefix n ++ [PrimString.cat prefix (string_of_nat n)].
Proof. unfold names. now rewrite seq_S, map_app. Qed.

Theorem gensyms_io_correct prefix n (w : ST.mem V * world) :
  spec (gensyms_io (R := ST.model_refs) prefix n) w (fun w' result =>
    result = names prefix n /\ output (snd w') = output (snd w) ++ flat_map line (names prefix n)).
Proof.
  unfold gensyms_io, start_counter.
  apply spec_bind, (spec_at fst), new_ref. cbn [put part_fst]. set (ctr := ST.fresh _). set (m := write_at _ _ _).
  apply spec_bind. eapply spec_weaken;
    [| apply (for_each_with (fun xs acc (w' : ST.mem V * world) => exists k,
         xs = seq k (n - k) /\ k <= n /\ acc = rev (names prefix k) /\ read_at (V := V) ctr (fst w') = Some k /\
         output (snd w') = output (snd w) ++ flat_map line (names prefix k))) ].
  - intros w' acc (k & Hk & Hle & -> & _ & Hout). assert (k = n) as -> by (destruct (n - k) eqn:?; [ lia | discriminate Hk ]).
    apply spec_ret. split; [ apply rev_involutive | exact Hout ].
  - intros x xs acc w' (k & Hk & Hle & -> & Hread & Hout).
    destruct (n - k) as [| r] eqn:Hr; [ discriminate Hk |]. injection Hk as -> ->.
    unfold gensym_io, counter_next. apply spec_bind, spec_bind.
    apply spec_bind, (spec_at fst). eapply read_ref; [ exact Hread |].
    apply spec_bind, (spec_at fst), write_ref. apply spec_ret.
    apply spec_bind, (spec_at snd), spec_print_endline. apply spec_ret, spec_ret.
    exists (S k). rewrite names_S, rev_unit, flat_map_app. cbn -[to_list names read_at write_at]. repeat split.
    + f_equal. lia.
    + lia.
    + rewrite read_at_write_at_eq. f_equal. lia.
    + rewrite Hout, app_nil_r. unfold line. now rewrite !app_assoc.
  - exists 0. rewrite Nat.sub_0_r. repeat split; [ lia | apply read_at_write_at_eq | cbn; now rewrite app_nil_r ].
Qed.
End Console.
