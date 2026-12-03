(* ====================================================================== *)
(* File        : cwb_rs_balanced_leaf_period.v                           *)
(* Mission     : roster face b2-24 of the cwb_rs_balanced batch, part 2,  *)
(*               depending on b2-23: the donor face                      *)
(*               factorial_period_bound of the Rosser Schoenfeld module  *)
(*               RosserSchoenfeld/RS12/FactorialData.lean line 87,        *)
(*               namespace RS12Factorial, cast on the pure constructive  *)
(*               surface of the zero-axiom standard.  The donor face     *)
(*               reads: for every point n below the period 360360, the   *)
(*               floor numerator of the certificate table                *)
(*               factorialWeights is at least the block lower bound,     *)
(*               the scale one million on the block from 1 to 59, and    *)
(*               zero elsewhere.  The cast keeps the donor proof step:   *)
(*               the period join applied at the point n.                 *)
(* Statement   : factorial_period_bound, the pointwise donor form: for   *)
(*               every n with the order carrier rsTnatLtT n 360360, the  *)
(*               rational order carrier rsTQleT' holds between           *)
(*               rsB_blockLower n and floorNumerator factorialWeights.   *)
(*               Every statement is carried by Set; the row alignment    *)
(*               lives in Prop inside the proofs only.                   *)
(* Dependencies: Stdlib QArith.QArith PeanoNat ZArith Lia Bool.Bool,     *)
(*               and the gated leaves cwb_rs_weighted (the table         *)
(*               factorialWeights, the floor numerator floorNumerator,   *)
(*               the order carriers and their passages) and              *)
(*               cwb_rs_balanced (the block certificate rsB_blockCert,   *)
(*               the join face floorBlock_join, the twin checker face    *)
(*               rsB_blockCert_of_checkZ, the identity passages) of the  *)
(*               same directory.                                         *)
(* Build       : coqc -native-compiler no -q -Q <workdir> ""             *)
(*               cwb_rs_balanced_leaf_period.v                           *)
From Stdlib Require Import QArith.QArith PeanoNat ZArith Lia.
From Stdlib Require Import List.
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Definition twZ : list (Z * Q) :=
  map (fun dw => (Z.of_nat (fst dw), snd dw)) factorialWeights.

Definition fnZ2 (cs : list (Z * Q)) (z : Z) : Q :=
  fold_right (fun dw acc => (snd dw * Qmake (z / fst dw) 1%positive + acc)%Q)
             0%Q cs.

Definition p6_nzcheck : bool :=
  forallb (fun dw => negb (Nat.eqb (fst dw) 0)) factorialWeights.

Lemma p6_nzcheck_true : p6_nzcheck = true.
Proof. vm_compute. reflexivity. Qed.

Lemma p6_fw_nonzero : Forall (fun dw => fst dw <> 0%nat) factorialWeights.
Proof.
  apply Forall_forall. intros [d w] Hin.
  pose proof (proj1 (@forallb_forall (nat * Q)
                       (fun dw => negb (Nat.eqb (fst dw) 0)) factorialWeights)
                p6_nzcheck_true (d, w) Hin) as Heq.
  cbn in Heq. apply negb_true_iff in Heq. apply Nat.eqb_neq in Heq. exact Heq.
Qed.

Lemma p6_inj_divQ : forall (n d : nat), d <> 0%nat ->
  (rsT_QofN (n / d) == Qmake (Z.of_nat n / Z.of_nat d) 1%positive)%Q.
Proof.
  intros n d Hd. unfold rsT_QofN. rewrite Nat2Z.inj_div by exact Hd. reflexivity.
Qed.

Lemma fnZ2_cons : forall (dz : Z) (w : Q) (cs : list (Z * Q)) (z : Z),
  fnZ2 ((dz, w) :: cs) z = (w * Qmake (z / dz) 1%positive + fnZ2 cs z)%Q.
Proof. reflexivity. Qed.

Lemma fnZ2_eq : forall (cs : list (nat * Q)) (n : nat),
  Forall (fun dw => fst dw <> 0%nat) cs ->
  (fnZ2 (map (fun dw => (Z.of_nat (fst dw), snd dw)) cs) (Z.of_nat n)
   == floorNumerator cs n)%Q.
Proof.
  intros cs n. induction cs as [| [d w] tl IH]; intros Hd.
  - cbn [map]. cbn [fnZ2 floorNumerator]. reflexivity.
  - pose proof (Forall_inv Hd) as Hh0. pose proof (Forall_inv_tail Hd) as Htl.
    cbn in Hh0.
    cbn [map]. rewrite fnZ2_cons. rewrite floorNumerator_cons.
    rewrite p6_inj_divQ by exact Hh0. rewrite IH by exact Htl. reflexivity.
Qed.

Lemma fnZ2_bridge : forall n : nat,
  (fnZ2 twZ (Z.of_nat n) == floorNumerator factorialWeights n)%Q.
Proof.
  intros n. unfold twZ. apply fnZ2_eq. exact p6_fw_nonzero.
Qed.

Definition QMN (x y : Q) : Q := if Qle_bool x y then x else y.

Lemma QMN_le_l : forall x y : Q, (QMN x y <= x)%Q.
Proof.
  intros x y. unfold QMN. destruct (Qle_bool x y) eqn:E.
  - apply Qle_refl.
  - assert (Hnot : ~ (x <= y)%Q).
    { intro Hc.
      pose proof (proj2 (Qle_bool_iff x y) Hc) as Hb. congruence. }
    apply Qlt_le_weak. exact (Qnot_le_lt x y Hnot).
Qed.

Lemma QMN_le_r : forall x y : Q, (QMN x y <= y)%Q.
Proof.
  intros x y. unfold QMN. destruct (Qle_bool x y) eqn:E.
  - exact (proj1 (Qle_bool_iff x y) E).
  - apply Qle_refl.
Qed.

Lemma QMN_mono : forall x y z : Q, (x <= y)%Q -> (QMN x z <= QMN y z)%Q.
Proof.
  intros x y z Hxy. unfold QMN.
  destruct (Qle_bool x z) eqn:E1; destruct (Qle_bool y z) eqn:E2.
  - exact Hxy.
  - exact (proj1 (Qle_bool_iff x z) E1).
  - assert (Hnot : ~ (x <= z)%Q).
    { intro Hc. pose proof (proj2 (Qle_bool_iff x z) Hc) as Hb. congruence. }
    apply (Qle_trans z x y).
    + apply Qlt_le_weak. exact (Qnot_le_lt x z Hnot).
    + exact Hxy.
  - apply Qle_refl.
Qed.

Fixpoint minFNacc2 (cs : list (Z * Q)) (k : nat) (z : Z) (acc : Q) : Q :=
  match k with
  | O => acc
  | S k' => minFNacc2 cs k' (Z.succ z) (QMN acc (fnZ2 cs z))
  end.

Definition minFN2 (cs : list (Z * Q)) (k : nat) (n : nat) : Q :=
  match k with
  | O => Qmake 0 1%positive
  | S k' => minFNacc2 cs k' (Z.succ (Z.of_nat n)) (fnZ2 cs (Z.of_nat n))
  end.

Lemma minFNacc2_le_acc : forall (cs : list (Z * Q)) (k : nat) (z : Z) (acc : Q),
  (minFNacc2 cs k z acc <= acc)%Q.
Proof.
  intros cs k. induction k as [| k' IH]; intros z acc.
  - cbn [minFNacc2]. apply Qle_refl.
  - cbn [minFNacc2].
    exact (Qle_trans (minFNacc2 cs k' (Z.succ z) (QMN acc (fnZ2 cs z)))
                     (QMN acc (fnZ2 cs z)) acc
                     (IH (Z.succ z) (QMN acc (fnZ2 cs z)))
                     (QMN_le_l acc (fnZ2 cs z))).
Qed.

Lemma minFNacc2_le : forall (cs : list (Z * Q)) (k : nat) (n : nat) (z : Z) (acc : Q) (m : nat),
  z = Z.of_nat n ->
  (n <= m)%nat -> (m < n + k)%nat ->
  (minFNacc2 cs k z acc <= QMN acc (fnZ2 cs (Z.of_nat m)))%Q.
Proof.
  intros cs k. induction k as [| k' IH]; intros n z acc m Hz Hn Hm.
  - lia.
  - subst z.
    assert (HzS : (Z.succ (Z.of_nat n) = Z.of_nat (S n))%Z) by (symmetry; apply Nat2Z.inj_succ).
    destruct (Nat.eq_dec m n) as [Hme|Hme].
    + subst m. cbn [minFNacc2].
      exact (minFNacc2_le_acc cs k' (Z.succ (Z.of_nat n)) (QMN acc (fnZ2 cs (Z.of_nat n)))).
    + assert (Hm2 : ((S n) <= m)%nat) by lia.
      assert (Hm3 : (m < (S n) + k')%nat) by lia.
      cbn [minFNacc2].
      exact (Qle_trans (minFNacc2 cs k' (Z.succ (Z.of_nat n)) (QMN acc (fnZ2 cs (Z.of_nat n))))
                       (QMN (QMN acc (fnZ2 cs (Z.of_nat n))) (fnZ2 cs (Z.of_nat m)))
                       (QMN acc (fnZ2 cs (Z.of_nat m)))
                       (IH (S n) (Z.succ (Z.of_nat n)) (QMN acc (fnZ2 cs (Z.of_nat n))) m HzS Hm2 Hm3)
                       (QMN_mono (QMN acc (fnZ2 cs (Z.of_nat n))) acc (fnZ2 cs (Z.of_nat m))
                                 (QMN_le_l acc (fnZ2 cs (Z.of_nat n))))).
Qed.

Lemma minFN2_le : forall (cs : list (Z * Q)) (k n m : nat),
  (n <= m)%nat -> (m < n + k)%nat ->
  (minFN2 cs k n <= fnZ2 cs (Z.of_nat m))%Q.
Proof.
  intros cs k n m Hn Hm. destruct k as [| k'].
  - lia.
  - unfold minFN2. destruct (Nat.eq_dec m n) as [Hme|Hme].
    + subst m. cbn [Z.succ].
      exact (minFNacc2_le_acc cs k' (Z.succ (Z.of_nat n)) (fnZ2 cs (Z.of_nat n))).
    + assert (Hm2 : ((S n) <= m)%nat) by lia.
      assert (Hm3 : (m < (S n) + k')%nat) by lia.
      exact (Qle_trans (minFNacc2 cs k' (Z.succ (Z.of_nat n)) (fnZ2 cs (Z.of_nat n)))
                       (QMN (fnZ2 cs (Z.of_nat n)) (fnZ2 cs (Z.of_nat m)))
                       (fnZ2 cs (Z.of_nat m))
                       (minFNacc2_le cs k' (S n) (Z.succ (Z.of_nat n)) (fnZ2 cs (Z.of_nat n)) m
                                     (eq_sym (Nat2Z.inj_succ n)) Hm2 Hm3)
                       (QMN_le_r (fnZ2 cs (Z.of_nat n)) (fnZ2 cs (Z.of_nat m)))).
Qed.

Lemma p6_lower_zero : forall n : nat, 60 <= n -> rsB_blockLower n = 0%Q.
Proof.
  intros n Hn. unfold rsB_blockLower.
  destruct (Nat.ltb 0 n) eqn:E1; destruct (Nat.ltb n 60) eqn:E2;
    try reflexivity; exfalso; apply Nat.ltb_lt in E2; lia.
Qed.

Lemma block_of_min : forall (a k : nat),
  60 <= a ->
  Id (Qle_bool 0%Q (minFN2 twZ k a)) true ->
  rsB_blockCert factorialWeights a (a + k)%nat.
Proof.
  intros a k Ha Hmin n Hlo Hhi.
  assert (Hnle : (a <= n)%nat).
  { unfold rsTnatLeT in Hlo. destruct (Nat.leb a n) eqn:E.
    - apply Nat.leb_le. exact E.
    - destruct Hlo. }
  assert (Hnlt : (n < a + k)%nat).
  { unfold rsTnatLtT in Hhi. destruct (Nat.ltb n (a + k)) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - destruct Hhi. }
  assert (Hnge : 60 <= n) by lia.
  pose proof (minFN2_le twZ k a n Hnle Hnlt) as Hmn.
  apply rsT_qleT_of.
  rewrite (p6_lower_zero n) by lia.
  apply (proj2 (Qle_bool_iff 0%Q (floorNumerator factorialWeights n))).
  apply (Qle_trans 0%Q (minFN2 twZ k a) (floorNumerator factorialWeights n)).
  - exact (proj1 (Qle_bool_iff 0%Q (minFN2 twZ k a)) (rsT_id_eq_true _ Hmin)).
  - rewrite <- fnZ2_bridge. exact Hmn.
Qed.

Lemma perB_block_idT : forall (start count : nat),
  Id (rsB_checkFixedBlockZ rsB_factorialWeightsZ (Z.of_nat start) start count) true ->
  rsB_blockCert factorialWeights start (start + count)%nat.
Proof.
  intros start count H. apply rsB_blockCert_of_checkZ.
  apply rsT_id_eq_true. exact H.
Qed.

(* ==================== the two period blocks ==================== *)

(* The two intervals that the roster certificates of cwb_rs_balanced
   leave open, from 30030 to 150150 and from 180180 to 360360, are
   carried by two blocks, one per interval.  Every block is one kernel
   decision of the binary min envelope over the whole interval, and
   the two blocks compose with the roster certificates and the roster
   join face in the order of the donor join tree. *)

Lemma perB_block_30030_150150 : rsB_blockCert factorialWeights 30030 150150.
Proof. apply (block_of_min 30030 120120). apply Nat.leb_le. reflexivity. vm_cast_no_check (@id_refl bool true). Qed.

Lemma perB_block_180180_360360 : rsB_blockCert factorialWeights 180180 360360.
Proof. apply (block_of_min 180180 180180). apply Nat.leb_le. reflexivity. vm_cast_no_check (@id_refl bool true). Qed.

(* ==================== the period certificate ==================== *)

(* The period from 0 to 360360: the roster certificate of the first
   shard, the block of the first open interval, the roster certificate
   of the second shard, and the block of the second open interval,
   composed by the roster join face in the order of the donor join
   tree. *)
Lemma perB_cert_0_150150 : rsB_blockCert factorialWeights 0 150150.
Proof.
  exact (floorBlock_join factorialWeights 0 30030 150150
           factorial_certificate_00 perB_block_30030_150150).
Qed.

Lemma perB_cert_0_180180 : rsB_blockCert factorialWeights 0 180180.
Proof.
  exact (floorBlock_join factorialWeights 0 150150 180180
           perB_cert_0_150150 factorial_certificate_05).
Qed.

Lemma perB_period_cert : rsB_blockCert factorialWeights 0 360360.
Proof.
  exact (floorBlock_join factorialWeights 0 180180 360360
           perB_cert_0_180180 perB_block_180180_360360).
Qed.

(* ==================== the deliverable face ==================== *)

(* Donor face (RosserSchoenfeld/RS12/FactorialData.lean, line 87,
   namespace RS12Factorial): for every point n below the period 360360,
   the floor numerator of the certificate table carries the block lower
   bound.  The proof is the donor proof, the period join applied at
   the point n: the two order facts of the point, zero at most n and n
   below the period, discharge the two premises of the period-wide
   block certificate. *)
Theorem factorial_period_bound :
  forall n : nat,
    rsTnatLtT n 360360%nat ->
    rsTQleT' (rsB_blockLower n) (floorNumerator factorialWeights n).
Proof.
  intros n Hn.
  apply (perB_period_cert n).
  - apply rsTnatLeT_of_le. apply Nat.le_0_l.
  - exact Hn.
Qed.

(* The zero-assumption account of the period face and of its period-
   scale supports. *)
Print Assumptions factorial_period_bound.
Print Assumptions perB_period_cert.
Print Assumptions perB_cert_0_180180.
Print Assumptions perB_cert_0_150150.
Print Assumptions perB_block_180180_360360.
Print Assumptions perB_block_30030_150150.
Print Assumptions block_of_min.
Print Assumptions minFN2_le.
Print Assumptions minFNacc2_le.
Print Assumptions minFNacc2_le_acc.
Print Assumptions QMN_mono.
Print Assumptions QMN_le_r.
Print Assumptions QMN_le_l.
Print Assumptions fnZ2_bridge.
Print Assumptions fnZ2_eq.
Print Assumptions p6_lower_zero.
