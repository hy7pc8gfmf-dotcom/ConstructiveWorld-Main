(* ===================================================================== *)
(* File name: cp89c_s4_leaf_facts.v                                      *)
(* Mission: the propositional consequences of the completeness lemma:    *)
(*   the divisor scan cannot run out of fuel below 100000; the pair      *)
(*   list of the data leaf equals the (q, p) view of the scaled list;    *)
(*   and the counts of the scaled list, of the enumeration, and of its   *)
(*   parts above 114 and above 227 agree with the data leaf.             *)
(* Statement inventory: cp89_spf_none_step, cp89_spf_none_bound,         *)
(*   cp89_spf_total, cp89_zip_spec, cp89_events_eq_map,                  *)
(*   cp89_events_eq, cp89_scaled_count, cp89_sweep_count,                *)
(*   cp89_sweep_count_up, cp89_sweep_count_lo (Lemmas).                  *)
(* Dependencies: stdlib (NArith, ZArith, List, Bool, Lia); leaf_events_e *)
(*   (events, events_scaled, cp89_data_scaled_zip,                       *)
(*   cp89_data_scaled_zip_true, cp89_data_events_count,                  *)
(*   cp89_data_events_count_up, cp89_data_events_count_lo);              *)
(*   cp89c_s4_leaf_sweep.                                                *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s4_leaf_facts.v                                               *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List Bool Lia.

Require Import leaf_events_e.
Require Import cp89c_s4_leaf_sweep.

(* The scan with one unit of fuel less: either it has stopped, or the    *)
(* square of the start does not exceed q and the scan from the next      *)
(* integer ends empty too.                                                *)
Lemma cp89_spf_none_step : forall f d q,
  cp89_spf (S f) d q = None -> (d * d <= q)%N /\ cp89_spf f (N.succ d) q = None.
Proof.
  intros f d q H. simpl in H.
  destruct (N.ltb q (d * d)) eqn:Hlt; [discriminate H|].
  destruct (N.eqb (N.modulo q d) 0%N) eqn:Hm; [discriminate H|].
  split.
  - apply N.ltb_ge. exact Hlt.
  - exact H.
Qed.

(* An empty end of the scan forces q to be at least the square of the    *)
(* last integer the scan can reach.                                      *)
Lemma cp89_spf_none_bound : forall f d q,
  cp89_spf (S f) d q = None -> ((d + N.of_nat f) * (d + N.of_nat f) <= q)%N.
Proof.
  induction f as [|f IH]; intros d q H.
  - assert (Hz : N.of_nat 0%nat = (0 : N)) by reflexivity.
    rewrite Hz, N.add_0_r.
    exact (proj1 (cp89_spf_none_step 0 d q H)).
  - destruct (cp89_spf_none_step (S f) d q H) as [_ H'].
    specialize (IH (N.succ d) q H').
    rewrite N.add_succ_l in IH.
    rewrite Nat2N.inj_succ, N.add_succ_r.
    exact IH.
Qed.

(* Below 100000 the scan with fuel 400 never ends empty: an empty end    *)
(* would need q at least (2 + 399)^2 = 160801.                           *)
Lemma cp89_spf_total : forall q, (q < 100000)%N -> cp89_spf 400 2%N q <> None.
Proof.
  intros q Hq H.
  assert (Hb := cp89_spf_none_bound 399 2 q H).
  change (N.of_nat 399) with (399 : N) in Hb.
  assert (Hsq : ((2 + 399) * (2 + 399) = 160801)%N) by reflexivity.
  rewrite Hsq in Hb. lia.
Qed.

(* The zip scan of the data leaf says that the pair list is the (q, p)   *)
(* view of the scaled list.                                              *)
Lemma cp89_zip_spec : forall l1 l2,
  cp89_data_scaled_zip l1 l2 = true ->
  l1 = map (fun e : N * N * N * N => match e with (q, p, _, _) => (q, p) end) l2.
Proof.
  induction l1 as [|qp l1 IH]; intros l2 H.
  - destruct l2 as [|e2 l2].
    + reflexivity.
    + simpl in H. discriminate H.
  - destruct qp as [q1 p1]. destruct l2 as [|e2 l2].
    + simpl in H. discriminate H.
    + destruct e2 as [[[q2 p2] cu2] cl2].
      simpl in H. apply andb_true_iff in H. destruct H as [Hq Hr].
      apply andb_true_iff in Hq. destruct Hq as [H1 H2].
      apply N.eqb_eq in H1. apply N.eqb_eq in H2.
      subst q2. subst p2.
      simpl. f_equal. apply IH. exact Hr.
Qed.

Lemma cp89_events_eq_map : events =
  map (fun e : N * N * N * N => match e with (q, p, _, _) => (q, p) end) events_scaled.
Proof. exact (cp89_zip_spec events events_scaled cp89_data_scaled_zip_true). Qed.

Lemma cp89_events_eq : events = cp89_events_qp.
Proof. exact cp89_events_eq_map. Qed.

(* The counts: the scaled list that the replay walks, the enumeration,   *)
(* and its parts above 114 and above 227.                                *)
Lemma cp89_scaled_count : Nat.eqb (length events_scaled) (N.to_nat 9700) = true.
Proof.
  rewrite <- length_map with (f := fun e : N * N * N * N => match e with (q, p, _, _) => (q, p) end).
  rewrite <- cp89_events_eq_map. exact cp89_data_events_count.
Qed.

Lemma cp89_sweep_count : Nat.eqb (length cp89_expected_pps) (N.to_nat 9700) = true.
Proof. rewrite cp89_sweep_eq, <- cp89_events_eq. exact cp89_data_events_count. Qed.

Lemma cp89_sweep_count_up :
  Nat.eqb (length (filter (fun ev : N * N => match ev with (q, p) => N.leb 114 q end)
                          cp89_expected_pps))
          (N.to_nat 9660) = true.
Proof. rewrite cp89_sweep_eq, <- cp89_events_eq. exact cp89_data_events_count_up. Qed.

Lemma cp89_sweep_count_lo :
  Nat.eqb (length (filter (fun ev : N * N => match ev with (q, p) => N.leb 227 q end)
                          cp89_expected_pps))
          (N.to_nat 9638) = true.
Proof. rewrite cp89_sweep_eq, <- cp89_events_eq. exact cp89_data_events_count_lo. Qed.
