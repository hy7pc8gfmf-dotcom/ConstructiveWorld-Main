(* ===================================================================== *)
(* File        : cwb_wall_outer_window.v                                 *)
(* Mission. WP-A2-3, the outer window leaf: the full-range parameterized *)
(*   closer over the rs12 stem. Chain: the band-scan                     *)
(*   outer_scanB/outer_cnt over the rsi_baseZ prime-power detector; the  *)
(*   psi splice (outer_splice_psi) chaining the scan budget to           *)
(*   rsi_psi_ub through the per-row pin outer_strip_lb_pin; the budget   *)
(*   theorem outer_budget_N (constant pin outer_margin_pin, single       *)
(*   vm_compute); the pure-N lcm fold outer_lcm_fold_N (lcm_upto m ^     *)
(*   1024 <= 2 ^ Z.to_N (outer_scanB (N.to_nat m)), the per-step jump    *)
(*   via the prime-power divisor chain and outer_ppow_cap); the 64-power *)
(*   xfer outer_xfer_lcm64_N (no 1024-exponent nat pow anywhere); the    *)
(*   final two faces: outer_wall_full_of_psi : psi bound ->              *)
(*   wall_S_rs12_form and outer_lcm65_of_psi : psi bound -> lcm_upto     *)
(*   (4*n) <= 65^n in N. The canonical name wall_S_rs12 stays unused.    *)
(* Dependencies. cwb_wall_outer_strip1024 (base + q0..q3 + the pin),     *)
(*   cwb_wall_outer_ppow (bridge_ppow_baseZ), cwb_wall_cp89              *)
(*   (hl_lcm_upto/hl_le_t/wallcp89_swap_transport), cwb_wall_rs12        *)
(*   (wall_S_rs12_form), cwb_rs_induct, cwb_rs_induct_leaf_analytic      *)
(*   (rsil_c0), cp89n_div_kit (lcm_upto, divide_lcm_upto, the N-divide   *)
(*   kit). No legacy bridge module.                                      *)
(* Constructivity. pure constructive Prop face; kernel-closed (Print     *)
(*   Assumptions clean).                                                 *)
(* Build. coqc 9.3.0 rc=0; header magic 436f7121 000160bc; mtime newer   *)
(*   than source.                                                        *)
(* ===================================================================== *)

From Stdlib Require Import Bool List PeanoNat Lia Lqa.
From Stdlib Require Import ZArith NArith QArith.QArith.

Require Import cwb_rs_induct.
Require Import cwb_rs_induct_leaf_analytic.
Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_fseg_upper.
Require Import cwb_wall_cp89.
Require Import cwb_wall_rs12.
Require Import cwb_wall_outer_ppow.
Require Import cwb_wall_outer_strip_base.
Require Import cwb_wall_outer_strip1024.

Local Open Scope Q_scope.

(* ==================== Section 1. The band scan over nat ==================== *)

Definition outer_step_bits (m : nat) : Z :=
  match rsi_baseZ m with
  | Some q => outer_capB outer_B q
  | None => 0%Z
  end.

Definition outer_step_cnt (m : nat) : nat :=
  match rsi_baseZ m with
  | Some _ => 1%nat
  | None => 0%nat
  end.

Fixpoint outer_scanB (M : nat) : Z :=
  match M with
  | O => 0%Z
  | S k => (outer_scanB k + outer_step_bits (S k))%Z
  end.

Fixpoint outer_cnt (M : nat) : nat :=
  match M with
  | O => 0%nat
  | S k => (outer_cnt k + outer_step_cnt (S k))%nat
  end.

Lemma outer_capB_ge0 : forall p : Z, (0 <= outer_capB outer_B p)%Z.
Proof.
  intros p. unfold outer_capB, outer_B.
  pose proof (Z.log2_nonneg (Z.pow p (Z.of_N 1024%N))) as Hl.
  apply Z.le_trans with (m := Z.log2 (Z.pow p (Z.of_N 1024%N))).
  - exact Hl.
  - rewrite Z.add_1_r. apply Z.le_succ_diag_r.
Qed.

Lemma outer_step_bits_ge0 : forall m : nat, (0 <= outer_step_bits m)%Z.
Proof.
  intros m. unfold outer_step_bits.
  destruct (rsi_baseZ m) as [q |].
  - exact (outer_capB_ge0 q).
  - lia.
Qed.

Lemma outer_scanB_ge0 : forall M : nat, (0 <= outer_scanB M)%Z.
Proof.
  induction M as [| k IH]; cbn [outer_scanB].
  - lia.
  - pose proof (outer_step_bits_ge0 (S k)) as Hb. lia.
Qed.

Lemma outer_baseZ_some_ge2 : forall (m : nat) (q : Z),
  rsi_baseZ m = Some q -> (2 <= q)%Z.
Proof.
  intros m q Hsome. unfold rsi_baseZ in Hsome.
  destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Ep.
  - injection Hsome as Heq. subst q.
    unfold rsi_is_primeZ in Ep.
    apply andb_true_iff in Ep as [Hle _].
    apply (proj1 (Z.leb_le 2%Z (Z.of_nat m))). exact Hle.
  - apply find_some in Hsome. destruct Hsome as [_ Hfound].
    apply andb_true_iff in Hfound as [Hpow Hpr].
    unfold rsi_is_primeZ in Hpr. apply andb_true_iff in Hpr as [Hle _].
    apply (proj1 (Z.leb_le 2%Z q)). exact Hle.
Qed.

(* ==================== Section 2. The psi splice (G4-1) ==================== *)

Lemma outer_strip_lb_pin_plus : forall p : Z, (2 <= p)%Z ->
  (rsi_QofZ (outer_capB outer_B p) * outer_c_lo
   <= 1024 * rsi_prime_lnub p + outer_c_lo)%Q.
Proof.
  intros p Hp2.
  pose proof (outer_strip_lb_pin p Hp2) as Hpin.
  assert (Hclo0 : (0 < outer_c_lo)%Q)
    by (unfold Qlt, outer_c_lo; cbn [Qnum Qden]; lia).
  assert (Hsplit : (rsi_QofZ (outer_capB outer_B p - 1) + 1
                    == rsi_QofZ (outer_capB outer_B p))%Q).
  { unfold Qeq, rsi_QofZ, Qplus. cbn [Qnum Qden Qmult]. lia. }
  rewrite <- Hsplit.
  rewrite (Qmult_comm (rsi_QofZ (outer_capB outer_B p - 1) + 1) outer_c_lo).
  rewrite Qmult_plus_distr_r.
  rewrite (Qmult_comm outer_c_lo (rsi_QofZ (outer_capB outer_B p - 1))).
  rewrite (Qmult_comm outer_c_lo 1%Q).
  rewrite (Qmult_1_l outer_c_lo).
  apply (Qplus_le_compat (rsi_QofZ (outer_capB outer_B p - 1) * outer_c_lo)
           (1024 * rsi_prime_lnub p) outer_c_lo outer_c_lo).
  - exact Hpin.
  - apply Qle_refl.
Qed.

Lemma outer_QofN_one : (rsi_QofN 1%nat == 1)%Q.
Proof. unfold rsi_QofN, Qeq; cbn [Qnum Qden]; lia. Qed.

Lemma outer_splice_psi : forall M : nat,
  (rsi_QofZ (outer_scanB M) * outer_c_lo
   <= 1024 * rsi_psi_ub M + rsi_QofN (outer_cnt M) * outer_c_lo)%Q.
Proof.
  induction M as [| k IH]; cbn [outer_scanB outer_cnt rsi_psi_ub].
  - (* base: scanB 0 = 0, cnt 0 = 0, psi_ub 0 = 0 *)
    unfold rsi_QofZ, rsi_QofN. cbn [Qnum Qden].
    unfold outer_c_lo. cbn [Qnum Qden]. unfold Qle, Qmult, Qplus.
    cbn [Qnum Qden Qmult Qplus]. lia.
  - destruct (rsi_baseZ (S k)) as [q |] eqn:Hbase.
    + assert (Hq2 : (2 <= q)%Z) by (apply (outer_baseZ_some_ge2 (S k)); exact Hbase).
      unfold rsi_lambda_ub, outer_step_bits, outer_step_cnt.
      rewrite Hbase.
      cbn [outer_scanB outer_cnt rsi_psi_ub].
      pose proof (outer_strip_lb_pin_plus q Hq2) as Hcap.
      rewrite (rsi_QofZ_add_eq (outer_scanB k) (outer_capB outer_B q)).
      rewrite (rsi_QofN_add_eq (outer_cnt k) 1%nat).
      rewrite !outer_Qmult_distr_r, Qmult_plus_distr_r.
      assert (Hreorder : (1024 * rsi_psi_ub k + 1024 * rsi_prime_lnub q)
                         + (rsi_QofN (outer_cnt k) * outer_c_lo
                            + rsi_QofN 1%nat * outer_c_lo)
                         == (1024 * rsi_psi_ub k
                             + rsi_QofN (outer_cnt k) * outer_c_lo)
                            + (1024 * rsi_prime_lnub q
                               + rsi_QofN 1%nat * outer_c_lo))
        by ring.
      rewrite Hreorder.
      apply rsi_Qplus_le_compat.
      * exact IH.
      * rewrite outer_QofN_one, (Qmult_1_l outer_c_lo).
        exact Hcap.
    + unfold rsi_lambda_ub, outer_step_bits, outer_step_cnt.
      rewrite Hbase.
      cbn [outer_scanB outer_cnt rsi_psi_ub].
      rewrite Z.add_0_r, Nat.add_0_r, Qplus_0_r.
      exact IH.
Qed.
(* ==================== Section 3. The budget theorem (G4-2) ==================== *)

Lemma outer_cnt_le_id : forall M : nat, (outer_cnt M <= M)%nat.
Proof.
  induction M as [| k IH]; cbn [outer_cnt].
  - lia.
  - unfold outer_step_cnt. destruct (rsi_baseZ (S k)); lia.
Qed.

Lemma outer_margin_pin : (4 * outer_c_lo
                          <= 1024 * (6 * outer_c_lo - 4 * rsil_c0))%Q.
Proof.
  apply (proj1 (Qle_bool_iff (4 * outer_c_lo)
                (1024 * (6 * outer_c_lo - 4 * rsil_c0)))).
  vm_compute. reflexivity.
Qed.

Lemma outer_QofZ_le_inv : forall a b : Z,
  (rsi_QofZ a <= rsi_QofZ b)%Q -> (a <= b)%Z.
Proof.
  intros a b H.
  apply (proj2 (Qle_bool_iff (rsi_QofZ a) (rsi_QofZ b))) in H.
  unfold rsi_QofZ in H. cbn [Qnum Qden Qle_bool] in H.
  apply Z.leb_le in H. rewrite !Z.mul_1_r in H. exact H.
Qed.

Theorem outer_budget_N : forall n : nat,
  rsiQleT (rsi_psi_ub (4 * n)) (rsi_QofN (4 * n) * rsil_c0)%Q ->
  (outer_scanB (4 * n) <= 6 * 1024 * Z.of_nat n)%Z.
Proof.
  intros n Hq.
  pose proof (rsi_qleT_imp_le _ _ Hq) as Hpsi.
  pose proof (outer_splice_psi (4 * n)) as Hsp.
  assert (Hclo : (0 < outer_c_lo)%Q)
    by (unfold Qlt, outer_c_lo; cbn [Qnum Qden]; lia).
  assert (HNn : (0 <= rsi_QofZ (Z.of_nat n))%Q)
    by (apply rsi_QofZ_pos; lia).
  assert (HQ4 : (rsi_QofZ (Z.of_nat (4 * n)) == 4 * rsi_QofZ (Z.of_nat n))%Q).
  { unfold Qeq, rsi_QofN, rsi_QofZ. cbn [Qnum Qden Qmult].
    rewrite Nat2Z.inj_mul. lia. }
  change (rsi_QofN (4 * n)) with (rsi_QofZ (Z.of_nat (4 * n))) in Hpsi.
  rewrite HQ4 in Hpsi.
  assert (HcntQ : (rsi_QofN (outer_cnt (4 * n))
                   <= 4 * rsi_QofZ (Z.of_nat n))%Q).
  { apply (Qle_trans _ (rsi_QofZ (Z.of_nat (4 * n)))).
    - change (rsi_QofN (outer_cnt (4 * n)))
        with (rsi_QofZ (Z.of_nat (outer_cnt (4 * n)))).
      apply outer_QofZ_le.
      apply (proj1 (Nat2Z.inj_le (outer_cnt (4 * n)) (4 * n))).
      apply outer_cnt_le_id.
    - rewrite HQ4. apply Qle_refl. }
  assert (HQ64 : (6144 * rsi_QofZ (Z.of_nat n)
                  == rsi_QofZ (6 * 1024 * Z.of_nat n))%Q).
  { unfold Qeq, rsi_QofZ. cbn [Qnum Qden Qmult]. lia. }
  assert (Hms : (4096 * (rsi_QofZ (Z.of_nat n) * rsil_c0)
                 + 4 * rsi_QofZ (Z.of_nat n) * outer_c_lo
                 <= 6144 * (rsi_QofZ (Z.of_nat n) * outer_c_lo))%Q).
  { assert (Hms_rw : (6144 * (rsi_QofZ (Z.of_nat n) * outer_c_lo)
                      == 4096 * (rsi_QofZ (Z.of_nat n) * rsil_c0)
                         + rsi_QofZ (Z.of_nat n)
                           * (1024 * (6 * outer_c_lo - 4 * rsil_c0)))%Q)
      by ring.
    rewrite Hms_rw.
    apply Qplus_le_compat.
    - apply Qle_refl.
    - assert (Hms_rw2 : (4 * rsi_QofZ (Z.of_nat n) * outer_c_lo
                         == (4 * outer_c_lo) * rsi_QofZ (Z.of_nat n))%Q)
        by ring.
      assert (Hms_rw3 : (rsi_QofZ (Z.of_nat n)
                         * (1024 * (6 * outer_c_lo - 4 * rsil_c0))
                         == (1024 * (6 * outer_c_lo - 4 * rsil_c0))
                            * rsi_QofZ (Z.of_nat n))%Q)
        by ring.
      rewrite Hms_rw2, Hms_rw3.
      apply Qmult_le_compat_r.
      + exact outer_margin_pin.
      + exact HNn. }
  assert (Hchain : (rsi_QofZ (outer_scanB (4 * n)) * outer_c_lo
                    <= rsi_QofZ (6 * 1024 * Z.of_nat n) * outer_c_lo)%Q).
  { rewrite <- HQ64.
    apply (Qle_trans _ (1024 * rsi_psi_ub (4 * n)
                        + rsi_QofN (outer_cnt (4 * n)) * outer_c_lo)).
    - exact Hsp.
    - apply (Qle_trans _ (1024 * (4 * rsi_QofZ (Z.of_nat n) * rsil_c0)
                          + 4 * rsi_QofZ (Z.of_nat n) * outer_c_lo)).
      + apply Qplus_le_compat.
        * rewrite (Qmult_comm 1024 (rsi_psi_ub (4 * n))).
          rewrite (Qmult_comm 1024 (4 * rsi_QofZ (Z.of_nat n) * rsil_c0)).
          apply Qmult_le_compat_r; [exact Hpsi |].
          apply (proj1 (Qle_bool_iff 0%Q 1024%Q)); vm_compute; reflexivity.
        * apply Qmult_le_compat_r; [exact HcntQ |].
          unfold Qle, outer_c_lo. cbn [Qnum Qden]. lia.
      + assert (Hrw1 : (1024 * (4 * rsi_QofZ (Z.of_nat n) * rsil_c0)
                        == 4096 * (rsi_QofZ (Z.of_nat n) * rsil_c0))%Q)
          by ring.
        assert (Hrw2 : (6144 * rsi_QofZ (Z.of_nat n) * outer_c_lo
                        == 6144 * (rsi_QofZ (Z.of_nat n) * outer_c_lo))%Q)
          by ring.
        rewrite Hrw1, Hrw2.
        exact Hms. }
  assert (Hdiv : (outer_scanB (4 * n) <= 6 * 1024 * Z.of_nat n)%Z).
  { unfold rsi_QofZ, Qle, outer_c_lo in Hchain.
    cbn [Qmult Qnum Qden] in Hchain.
    lia. }
  exact Hdiv.
Qed.

(* ==================== Section 4. The lcm machinery (G5-0) ==================== *)

Lemma outer_ZofN_ZtoN : forall z : Z, (0 <= z)%Z -> Z.of_N (Z.to_N z) = z.
Proof.
  intros z Hz. destruct z as [| zz | zz].
  - reflexivity.
  - reflexivity.
  - exfalso.
    assert (Hneg : (Zneg zz < 0)%Z) by apply Zlt_neg_0.
    lia.
Qed.

Lemma outer_ZtoN_of_nat : forall k : nat, Z.to_N (Z.of_nat k) = N.of_nat k.
Proof.
  intros [| k].
  - reflexivity.
  - cbn [Z.of_nat N.of_nat Z.to_N]. reflexivity.
Qed.

Lemma outer_N_Zto_nat_bridge : forall x : N, N.to_nat x = Z.to_nat (Z.of_N x).
Proof.
  intros [| p].
  - reflexivity.
  - cbn [N.to_nat Z.of_N Z.to_nat]. reflexivity.
Qed.

Lemma outer_Nto_nat_mono : forall x y : N,
  (x <= y)%N -> (N.to_nat x <= N.to_nat y)%nat.
Proof.
  intros x y Hxy.
  rewrite (outer_N_Zto_nat_bridge x), (outer_N_Zto_nat_bridge y).
  apply (proj1 (Z2Nat.inj_le (Z.of_N x) (Z.of_N y)
                  (proj1 (N2Z.inj_le 0%N x) (N.le_0_l x))
                  (proj1 (N2Z.inj_le 0%N y) (N.le_0_l y)))).
  apply (proj1 (N2Z.inj_le x y) Hxy).
Qed.

Lemma outer_gcd_comm_1 : forall a b : N, N.gcd a b = 1%N -> N.gcd b a = 1%N.
Proof.
  intros a b H.
  apply (N.divide_1_r (N.gcd b a)).
  apply N.divide_trans with (N.gcd a b).
  - apply N.gcd_greatest; [apply N.gcd_divide_r | apply N.gcd_divide_l].
  - rewrite H. apply N.divide_refl.
Qed.

Lemma outer_gcd_mul_dvd_1 : forall x y z : N,
  N.gcd x z = 1%N -> N.gcd y z = 1%N -> N.gcd (x * y) z = 1%N.
Proof.
  intros x y z Hxz Hyz.
  destruct (N.eq_dec (N.gcd (x * y) z) 1%N) as [H1 | HN1].
  - exact H1.
  - exfalso.
    set (d := N.gcd (x * y) z) in *.
    assert (Hdx1 : N.gcd d x = 1%N).
    { assert (Hgdx : (N.gcd d x | N.gcd x z)%N).
      { apply N.gcd_greatest.
        - apply N.gcd_divide_r.
        - apply N.divide_trans with d; [apply N.gcd_divide_l | unfold d;
                                         apply N.gcd_divide_r]. }
      rewrite Hxz in Hgdx.
        exact (N.divide_1_r (N.gcd d x) Hgdx). }
    assert (Hdy : (d | y)%N).
    { apply (N.gauss d x y).
      - unfold d. apply N.gcd_divide_l.
      - exact Hdx1. }
    assert (Hdgz : (d | N.gcd y z)%N)
      by (apply N.gcd_greatest; [exact Hdy | unfold d; apply N.gcd_divide_r]).
    rewrite Hyz in Hdgz.
    assert (Hd1 : d = 1%N) by (exact (N.divide_1_r d Hdgz)).
    rewrite Hd1 in HN1. lia.
Qed.

Lemma outer_divide_le : forall x y : N,
  (x | y)%N -> (1 <= y)%N -> (x <= y)%N.
Proof.
  intros x y Hd H1.
  destruct Hd as [t Ht].
  destruct (N.eq_dec t 0%N) as [Et0 | Et0].
  - rewrite Et0 in Ht. exfalso. lia.
  - assert (Ht1 : (1 <= t)%N) by lia.
    apply N.le_trans with (1 * x)%N.
    + rewrite N.mul_1_l. apply N.le_refl.
    + rewrite Ht. apply N.mul_le_mono_r. exact Ht1.
Qed.

Lemma outer_lcm_simplify : forall x L : N,
  (x | L)%N -> (1 <= L)%N -> N.lcm L x = L.
Proof.
  intros x L Hd H1.
  assert (Hx : x <> 0%N).
  { intro Hx0. destruct Hd as [t Ht]. rewrite Hx0, N.mul_0_r in Ht.
    rewrite Ht in H1. exfalso. lia. }
  assert (Hg : N.gcd L x = x%N).
  { apply N.divide_antisym.
    - exact (N.gcd_divide_r L x).
    - apply N.gcd_greatest; [exact Hd | apply N.divide_refl]. }
  unfold N.lcm. rewrite Hg.
  assert (Hxx : (x / x)%N = 1%N).
  { rewrite <- (N.mul_1_l x) at 1. rewrite N.div_mul by exact Hx. reflexivity. }
  rewrite Hxx. apply N.mul_1_r.
Qed.

Lemma outer_gcd_transfer : forall a b : nat,
  N.of_nat (Nat.gcd a b) = N.gcd (N.of_nat a) (N.of_nat b).
Proof.
  intros a b.
  destruct (Nat.gcd_divide_l a b) as [k Hk].
  destruct (Nat.gcd_divide_r a b) as [l Hl].
  pose proof (f_equal N.of_nat Hk) as HkN.
  rewrite Nat2N.inj_mul in HkN.
  pose proof (f_equal N.of_nat Hl) as HlN.
  rewrite Nat2N.inj_mul in HlN.
  apply N.divide_antisym.
  - apply N.gcd_greatest.
    + exists (N.of_nat k). exact HkN.
    + exists (N.of_nat l). exact HlN.
  - set (g := N.gcd (N.of_nat a) (N.of_nat b)) in *.
    pose proof (N.gcd_divide_l (N.of_nat a) (N.of_nat b)) as Hga.
    pose proof (N.gcd_divide_r (N.of_nat a) (N.of_nat b)) as Hgb.
    destruct Hga as [ma Hta]. destruct Hgb as [mb Htb].
    assert (Hna : Nat.divide (N.to_nat g) a).
    { exists (N.to_nat ma).
      rewrite <- (Nat2N.id a). rewrite Hta. rewrite N2Nat.inj_mul.
      reflexivity. }
    assert (Hnb : Nat.divide (N.to_nat g) b).
    { exists (N.to_nat mb).
      rewrite <- (Nat2N.id b). rewrite Htb. rewrite N2Nat.inj_mul.
      reflexivity. }
    pose proof (Nat.gcd_greatest a b (N.to_nat g) Hna Hnb) as Hgn.
    destruct Hgn as [mc Hmc].
    exists (N.of_nat mc).
    rewrite Hmc at 1. rewrite Nat2N.inj_mul. rewrite N2Nat.id.
    reflexivity.
Qed.

Lemma outer_nat_div_transfer : forall a b : nat, (0 < b)%nat ->
  N.of_nat (a / b)%nat = (N.of_nat a / N.of_nat b)%N.
Proof.
  intros a b Hb.
  apply N2Nat.inj.
  rewrite N2Nat.inj_div, !Nat2N.id. reflexivity.
Qed.

Lemma outer_nat_lcm_transfer : forall x y : nat, (0 < y)%nat ->
  N.of_nat (Nat.lcm x y) = N.lcm (N.of_nat x) (N.of_nat y).
Proof.
  intros x y Hy.
  assert (Hg : (0 < Nat.gcd x y)%nat).
  { pose proof (Nat.gcd_divide_r x y) as Hd.
    destruct Hd as [z Hz].
    assert (Hgz : (Nat.gcd x y <> 0)%nat).
    { intro Gc. rewrite Gc, Nat.mul_0_r in Hz. lia. }
    apply Nat.neq_0_lt_0. exact Hgz. }
  assert (Hd : (0 < y / Nat.gcd x y)%nat).
  { pose proof (Nat.gcd_divide_r x y) as Hd2.
    destruct Hd2 as [z Hz].
    assert (Hz1 : (1 <= z)%nat).
    { destruct z as [|z'].
      - rewrite Nat.mul_0_l in Hz. lia.
      - lia. }
    assert (Hley : (Nat.gcd x y <= y)%nat) by nia.
    apply Nat.div_str_pos. split.
    - exact Hg.
    - exact Hley. }
  change (Nat.lcm x y) with (Nat.mul x (Nat.div y (Nat.gcd x y))).
  change (N.lcm (N.of_nat x) (N.of_nat y))
    with (N.mul (N.of_nat x)
                (N.div (N.of_nat y) (N.gcd (N.of_nat x) (N.of_nat y)))).
  rewrite Nat2N.inj_mul.
  rewrite (outer_nat_div_transfer y (Nat.gcd x y) Hg).
  rewrite outer_gcd_transfer.
  reflexivity.
Qed.

Lemma outer_hl_bridge : forall m : nat,
  hl_lcm_upto m = N.to_nat (lcm_upto (N.of_nat m)).
Proof.
  intro m.
  assert (H : N.of_nat (hl_lcm_upto m) = lcm_nat m).
  { induction m as [| k IH].
    - reflexivity.
    - cbn [hl_lcm_upto lcm_nat] in *.
      rewrite outer_nat_lcm_transfer by lia.
      rewrite IH. reflexivity. }
  apply Nat2N.inj.
  rewrite N2Nat.id.
  unfold lcm_upto.
  rewrite Nat2N.id.
  exact H.
Qed.

Lemma outer_lcm_upto_succ : forall m : N,
  lcm_upto (N.succ m) = N.lcm (lcm_upto m) (N.succ m)%N.
Proof.
  intros m. unfold lcm_upto.
  rewrite N2Nat.inj_succ, lcm_nat_S, Nat2N.inj_succ.
  f_equal. rewrite N2Nat.id. reflexivity.
Qed.

Lemma outer_coprime_split_or_ppow : forall y : N, (2 <= y)%N ->
  (exists a b : N, (2 <= a)%N /\ (2 <= b)%N /\ y = (a * b)%N /\ N.gcd a b = 1%N) \/
  (exists p e : N, cp89c_primespec p /\ (1 <= e)%N /\ y = N.pow p e).
Proof.
  intros y Hy2.
  assert (Hgen : forall t : nat, forall y : N, (y <= N.of_nat t)%N -> (2 <= y)%N ->
    (exists a b : N, (2 <= a)%N /\ (2 <= b)%N /\ y = (a * b)%N /\ N.gcd a b = 1%N) \/
    (exists p e : N, cp89c_primespec p /\ (1 <= e)%N /\ y = N.pow p e)).
  { induction t as [| t IH]; intros tv Htv Htv2.
    - cbn in Htv. exfalso. lia.
    - destruct (cp89c_prime_divisor tv Htv2) as [q [Hq2 Hqd]].
      destruct (N.eq_dec q tv) as [Eqy | NEqy].
      + right. exists q, 1%N. split; [exact Hq2 |]. split; [lia |].
        rewrite Eqy, N.pow_1_r. reflexivity.
      + destruct Hqd as [u Hu].
        assert (Hu2 : (2 <= u)%N).
        { destruct (N.eq_dec u 0%N) as [Eu0 | Eu0].
          - rewrite Eu0, N.mul_0_l in Hu. rewrite Hu in Htv2. lia.
          - destruct (N.eq_dec u 1%N) as [Eu1 | Eu1].
            + rewrite Eu1, N.mul_1_l in Hu. exfalso. apply NEqy.
              rewrite Hu. reflexivity.
            + lia. }
        assert (Hult : (u < tv)%N) by (rewrite Hu; apply cp89n_lt_mul; [lia | destruct Hq2 as [Hq2a _]; lia]).
        assert (Hut : (u <= N.of_nat t)%N) by lia.
        destruct (IH u Hut Hu2) as
          [[a [b [Ha [Hb [Hub Hgab]]]]] | [w [f [Hw [Hf1 Huw]]]]].
        * destruct (N.eq_dec (N.gcd q b) 1%N) as [Hgb1 | HgbN].
          -- left. exists ((q * a)%N), b.
             split; [ apply (N.le_trans 2%N (2 * 2)%N);
                      [lia | apply N.mul_le_mono; [apply (proj1 Hq2) | lia]] |].
             split; [exact Hb |]. split.
             ++ rewrite Hu, Hub. ring.
             ++ apply outer_gcd_mul_dvd_1; [exact Hgb1 | exact Hgab].
          -- assert (Hqb : (q | b)%N).
             { assert (Hgg : N.gcd q b = q%N).
               { destruct (cp89n_divisor_of_prime q (N.gcd q b) Hq2
                            (N.gcd_divide_l q b)) as [Hg1 | Hgq].
               - exfalso. rewrite Hg1 in HgbN. lia.
               - exact (eq_sym Hgq). }
               rewrite <- Hgg. apply N.gcd_divide_r. }
             assert (Hga1 : N.gcd q a = 1%N).
             { destruct (cp89n_divisor_of_prime q (N.gcd q a) Hq2
                          (N.gcd_divide_l q a)) as [Hg1 | Hgq].
               - exact Hg1.
               - exfalso.
                 assert (Hqa : (q | a)%N).
                 { apply (N.divide_trans q (N.gcd q a) a).
                   ++ rewrite <- Hgq. apply N.divide_refl.
                   ++ apply N.gcd_divide_r. }
                 assert (Hqg : (q | N.gcd a b)%N)
                   by (apply N.gcd_greatest; assumption).
                 rewrite Hgab in Hqg.
                 pose proof (N.divide_1_r q Hqg) as Hq1.
                 rewrite Hq1 in Hq2. lia. }
             left. exists ((q * b)%N), a.
             split; [ apply (N.le_trans 2%N (2 * 2)%N);
                      [lia | apply N.mul_le_mono; [apply (proj1 Hq2) | lia]] |].
             split; [exact Ha |]. split.
             ++ rewrite Hu, Hub. ring.
             ++ apply outer_gcd_mul_dvd_1;
                [exact Hga1 | apply outer_gcd_comm_1; exact Hgab].
        * destruct (N.eq_dec q w) as [Eqw | NEqw].
          -- right. exists q, (N.succ f).
             split; [exact Hq2 |]. split; [lia |].
             rewrite Hu, Huw, <- Eqw, cp89c_pow_succ. ring.
          -- left. exists q, (N.pow w f).
             split; [exact (proj1 Hq2) |].
             split.
             ++ apply (N.le_trans 2%N w); [apply (proj1 Hw) |].
                apply (N.le_trans w (N.pow w 1%N)).
                ** rewrite N.pow_1_r. apply N.le_refl.
                ** apply N.pow_le_mono_r; [pose proof (proj1 Hw) as Hwpos; lia | lia].
             ++ split.
                ** rewrite Hu, Huw. ring.
                ** destruct (N.eq_dec (N.gcd q (N.pow w f)) 1%N)
                     as [Hg1 | HgN].
                   --- exact Hg1.
                   --- exfalso.
                       assert (Hgq : N.gcd q (N.pow w f) = q%N).
                       { destruct (cp89n_divisor_of_prime q
                                     (N.gcd q (N.pow w f)) Hq2
                                     (N.gcd_divide_l q (N.pow w f)))
                            as [Hgg1 | Hggq].
                         - exfalso. rewrite Hgg1 in HgN. lia.
                         - exact (eq_sym Hggq). }
                       assert (Hqwf : (q | N.pow w f)%N).
                       { apply (N.divide_trans q (N.gcd q (N.pow w f))
                                  (N.pow w f)).
                         - rewrite Hgq. apply N.divide_refl.
                         - apply N.gcd_divide_r. }
                       pose proof (cp89c_ppow_prime_eq w f q Hw Hq2 Hf1 Hqwf)
                         as Hqw.
                       rewrite Hqw in NEqw. exfalso. apply NEqw.
                       reflexivity. }
  exact (Hgen (N.to_nat y) y
           ltac:(rewrite N2Nat.id; apply N.le_refl) Hy2).
Qed.
Lemma outer_lcm_jump : forall m : N,
  (lcm_upto (N.succ m) = lcm_upto m) \/
  (exists p e : N, cp89c_primespec p /\ (1 <= e)%N /\ N.succ m = N.pow p e /\
    (lcm_upto (N.succ m) <= lcm_upto m * p)%N).
Proof.
  intros m.
  destruct (N.eq_dec m 0%N) as [Ez | Ez].
  - left. rewrite Ez. reflexivity.
  - assert (Hm1 : (1 <= m)%N) by lia.
    destruct (outer_coprime_split_or_ppow (N.succ m) ltac:(lia)) as
      [[a [b [Ha [Hb [Hmul Hgab]]]]] | [p [e [Hp [He1 Hpow]]]]].
    + left. rewrite outer_lcm_upto_succ. apply outer_lcm_simplify.
      * assert (Ham : (a <= m)%N).
        { assert (Halt : (a < N.succ m)%N).
          { rewrite Hmul. apply cp89n_lt_mul; lia. }
          lia. }
        assert (Hbm : (b <= m)%N).
        { assert (Hblt : (b < N.succ m)%N).
          { rewrite Hmul, (N.mul_comm a b). apply cp89n_lt_mul; lia. }
          lia. }
        assert (Habm : (N.succ m | lcm_upto m)%N).
        { rewrite Hmul.
          destruct (divide_lcm_upto m a ltac:(lia) Ham) as [s Hs].
          destruct (divide_lcm_upto m b ltac:(lia) Hbm) as [t Ht].
          assert (Hbs : (b | s)%N).
          { apply (N.gauss b a s).
            - exists t. rewrite <- Ht, (N.mul_comm a s), <- Hs. reflexivity.
            - apply outer_gcd_comm_1. exact Hgab. }
          destruct Hbs as [u Hu].
          exists u. rewrite (N.mul_comm a b), N.mul_assoc, <- Hu, <- Hs. reflexivity. }
        exact Habm.
      * apply cp89f_lcm_upto_ge1.
    + right. exists p, e. split; [exact Hp |]. split; [exact He1 |].
      split; [exact Hpow |].
      assert (Hef : e = N.succ (N.pred e)) by (symmetry; apply N.succ_pred; lia).
      assert (Hp0 : p <> 0%N) by (pose proof (proj1 Hp); lia).
      assert (Hpe : (N.pow p e = p * N.pow p (N.pred e))%N).
      { rewrite Hef at 1. apply cp89c_pow_succ. }
      assert (Hxp1 : (N.pow p (N.pred e) | lcm_upto m)%N).
      { apply divide_lcm_upto.
        - pose proof (N.pow_nonzero p (N.pred e) Hp0) as Hnz. lia.
        - apply (proj1 (N.lt_succ_r (N.pow p (N.pred e)) m)).
          rewrite Hpow. rewrite Hpe.
          rewrite (N.mul_comm p (N.pow p (N.pred e))).
          apply cp89n_lt_mul.
          ++ pose proof (N.pow_nonzero p (N.pred e) Hp0). lia.
          ++ pose proof (proj1 Hp) as Hp2. lia. }
      assert (Hpep : (N.pow p e | lcm_upto m * p)%N).
      { destruct Hxp1 as [w Hw].
        exists w.
        rewrite Hw, Hpe. ring. }
      apply outer_divide_le.
      * rewrite outer_lcm_upto_succ, Hpow.
        apply N.lcm_least.
        { exists p. ring. }
        { exact Hpep. }
      * pose proof (proj1 Hp) as Hp2.
        apply (N.mul_le_mono 1%N (lcm_upto m) 1%N p).
        { apply cp89f_lcm_upto_ge1. }
        { lia. }
Qed.

(* ==================== Section 5. The pure-N fold (G5-1) ==================== *)

Lemma outer_ppow_cap_N : forall p : N, cp89c_primespec p ->
  (N.pow p outer_B <= N.pow 2%N (Z.to_N (outer_capB outer_B (Z.of_N p))))%N.
Proof.
  intros p Hp. destruct Hp as [Hp2 _].
  assert (Hp2Z : (2 <= Z.of_N p)%Z)
    by (apply (proj1 (N2Z.inj_le 2%N p)); exact Hp2).
  pose proof (outer_ppow_cap outer_B (Z.of_N p) ltac:(unfold outer_B; lia) Hp2Z)
    as HZ.
  apply (proj2 (N2Z.inj_le (N.pow p outer_B)
                  (N.pow 2%N (Z.to_N (outer_capB outer_B (Z.of_N p)))))).
  rewrite N2Z.inj_pow. rewrite N2Z.inj_pow.
  change (Z.of_N 2%N) with 2%Z.
  rewrite (outer_ZofN_ZtoN (outer_capB outer_B (Z.of_N p))
             (outer_capB_ge0 (Z.of_N p))).
  exact HZ.
Qed.

Lemma outer_step_bits_at : forall (m : nat) (q : Z),
  rsi_baseZ m = Some q -> outer_step_bits m = outer_capB outer_B q.
Proof.
  intros m q H. unfold outer_step_bits. rewrite H. reflexivity.
Qed.

Lemma outer_pow_le_mono_base : forall (b0 c0 k : N),
  (b0 <= c0)%N -> (N.pow b0 k <= N.pow c0 k)%N.
Proof.
  intros b0 c0 k Hbc.
  induction k as [| k IH] using N.peano_ind.
  - rewrite !N.pow_0_r. apply N.le_refl.
  - rewrite (N.pow_succ_r b0 k (N.le_0_l k)), (N.pow_succ_r c0 k (N.le_0_l k)).
    apply (N.le_trans _ (c0 * N.pow b0 k)%N).
    + apply N.mul_le_mono_r. exact Hbc.
    + apply (N.mul_le_mono_l (N.pow b0 k) (N.pow c0 k) c0). exact IH.
Qed.

Lemma outer_pow_mul_base : forall (a b k : N),
  (N.pow (a * b) k = N.pow a k * N.pow b k)%N.
Proof.
  intros a b k.
  induction k as [| k IH] using N.peano_ind.
  - rewrite !N.pow_0_r. reflexivity.
  - rewrite (N.pow_succ_r (a * b) k (N.le_0_l k)),
            (N.pow_succ_r a k (N.le_0_l k)),
            (N.pow_succ_r b k (N.le_0_l k)), IH.
    ring.
Qed.

Lemma outer_pow_expo_mul : forall (a b c : N),
  (N.pow a (b * c) = N.pow (N.pow a b) c)%N.
Proof.
  intros a b c.
  induction b as [| b IH] using N.peano_ind.
  - rewrite N.mul_0_l, !N.pow_0_r. rewrite N.pow_1_l. reflexivity.
  - rewrite N.mul_succ_l.
    rewrite (N.pow_add_r a (b * c) c).
    rewrite IH, (N.pow_succ_r a b (N.le_0_l b)).
    rewrite outer_pow_mul_base.
    rewrite (N.mul_comm (N.pow (N.pow a b) c) (N.pow a c)).
    reflexivity.
Qed.

Lemma outer_nat_pow_transfer : forall (a k : nat),
  N.of_nat (Nat.pow a k) = N.pow (N.of_nat a) (N.of_nat k).
Proof.
  intros a k.
  induction k as [| k IH].
  - reflexivity.
  - cbn [Nat.pow].
    rewrite Nat2N.inj_mul, IH, Nat2N.inj_succ.
    rewrite (N.pow_succ_r (N.of_nat a) (N.of_nat k) (N.le_0_l (N.of_nat k))).
    reflexivity.
Qed.

Theorem outer_lcm_fold_N : forall m : N,
  (N.pow (lcm_upto m) outer_B
   <= N.pow 2%N (Z.to_N (outer_scanB (N.to_nat m))))%N.
Proof.
  induction m as [| m IH] using N.peano_ind.
  - unfold lcm_upto. cbn [lcm_nat N.to_nat].
    rewrite N.pow_1_l.
    cbn [N.to_nat outer_scanB Z.to_N].
    rewrite N.pow_0_r. apply N.le_refl.
  - rewrite N2Nat.inj_succ.
    assert (Hsc : (Z.to_N (outer_scanB (S (N.to_nat m)))
                   = Z.to_N (outer_scanB (N.to_nat m))
                     + Z.to_N (outer_step_bits (S (N.to_nat m))))%N).
    { cbn [outer_scanB].
      apply Z2N.inj_add.
      - pose proof (outer_scanB_ge0 (N.to_nat m)). lia.
      - pose proof (outer_step_bits_ge0 (S (N.to_nat m))). lia. }
    destruct (outer_lcm_jump m) as [HeqL | [p [e [Hp [He1 [Hpow Hle]]]]]].
    + rewrite HeqL.
      apply (N.le_trans _ (N.pow 2%N (Z.to_N (outer_scanB (N.to_nat m))))).
      * exact IH.
      * apply N.pow_le_mono_r; [lia |].
        rewrite Hsc.
        pose proof (outer_step_bits_ge0 (S (N.to_nat m))). lia.
    + assert (Hbase : rsi_baseZ (S (N.to_nat m)) = Some (Z.of_N p)).
      { rewrite <- N2Nat.inj_succ, Hpow.
        exact (bridge_ppow_baseZ p e Hp He1). }
      assert (Hstep : outer_step_bits (S (N.to_nat m))
                      = outer_capB outer_B (Z.of_N p))
        by (apply (outer_step_bits_at (S (N.to_nat m)) (Z.of_N p) Hbase)).
      rewrite Hstep in Hsc.
      apply (N.le_trans _ (N.pow (lcm_upto m * p) outer_B)).
      * exact (outer_pow_le_mono_base (lcm_upto (N.succ m))
                 (lcm_upto m * p) outer_B Hle).
      * pose proof (outer_ppow_cap_N p Hp) as Hpc.
        rewrite outer_pow_mul_base.
        apply (N.le_trans _
                 (N.pow (lcm_upto m) outer_B
                  * N.pow 2%N (Z.to_N (outer_capB outer_B (Z.of_N p))))%N).
        -- apply N.mul_le_mono; [apply N.le_refl | exact Hpc].
        -- rewrite Hsc, (N.pow_add_r 2%N (Z.to_N (outer_scanB (N.to_nat m)))
             (Z.to_N (outer_capB outer_B (Z.of_N p)))).
           apply N.mul_le_mono; [exact IH | apply N.le_refl].
Qed.

(* ==================== Section 6. The 64-power xfer (G5-2) ==================== *)

Lemma outer_xfer_pow_base_le_N : forall a c b : N,
  (N.pow a b <= N.pow c b)%N -> (0 < b)%N -> (a <= c)%N.
Proof.
  intros a c b Hle Hb.
  destruct (N.le_gt_cases a c) as [Hac | Hca].
  - exact Hac.
  - exfalso.
    assert (Hcb0 : c <> 0%N).
    { intro Hc0. rewrite Hc0 in Hca, Hle.
      assert (Hbf : b = N.succ (N.pred b)) by (symmetry; apply N.succ_pred; lia).
      rewrite Hbf in Hle.
      assert (Hz : (N.pow 0%N (N.succ (N.pred b)) = 0%N)%N) by (rewrite (cp89c_pow_succ 0%N (N.pred b)); ring).
      rewrite Hz in Hle.
      assert (Ha0 : a <> 0%N) by lia.
      pose proof (N.pow_nonzero a (N.succ (N.pred b)) Ha0) as Hnz.
      lia. }
    destruct (N.eq_dec (N.pred b) 0%N) as [Ep0 | Ep0].
    + assert (Hbf : b = N.succ (N.pred b)) by (symmetry; apply N.succ_pred; lia).
      rewrite Ep0 in Hbf. cbn in Hbf.
      rewrite Hbf, !N.pow_1_r in Hle. lia.
    + assert (Hcb1 : (0 < N.pow c (N.pred b))%N).
      { pose proof (N.pow_nonzero c (N.pred b) Hcb0) as Hnz. lia. }
      assert (Hmono : (N.pow c (N.pred b) <= N.pow a (N.pred b))%N).
      { apply N.pow_le_mono_l. lia. }
      assert (Hbf : b = N.succ (N.pred b)) by (symmetry; apply N.succ_pred; lia).
      assert (Hst : (N.pow c b < N.pow a b)%N).
      { rewrite Hbf, (N.pow_succ_r c (N.pred b) (N.le_0_l (N.pred b))),
                (N.pow_succ_r a (N.pred b) (N.le_0_l (N.pred b))).
        apply (N.lt_le_trans (c * N.pow c (N.pred b))%N
                             (a * N.pow c (N.pred b))%N).
        - rewrite (N.mul_comm c (N.pow c (N.pred b))).
          rewrite (N.mul_comm a (N.pow c (N.pred b))).
          apply (proj1 (N.mul_lt_mono_pos_l (N.pow c (N.pred b)) c a Hcb1)).
          exact Hca.
        - rewrite (N.mul_comm a (N.pow c (N.pred b))),
                  (N.mul_comm a (N.pow a (N.pred b))).
          apply N.mul_le_mono_r. exact Hmono. }
      lia.
Qed.

Lemma outer_xfer_N64 : forall k : N, N.pow 2%N (6 * k) = N.pow 64%N k.
Proof.
  intros k. rewrite outer_pow_expo_mul.
  change (N.pow 2%N 6) with 64%N. reflexivity.
Qed.

Theorem outer_xfer_lcm64_N : forall n : nat, (1 <= n)%nat ->
  rsiQleT (rsi_psi_ub (4 * n)) (rsi_QofN (4 * n) * rsil_c0)%Q ->
  hl_le_t (hl_lcm_upto (4 * n)) (Nat.pow 64 n).
Proof.
  intros n Hn Hq.
  apply hl_le_to_le_t.
  pose proof (outer_hl_bridge (4 * n)) as Hhb.
  rewrite Hhb.
  pose proof (outer_lcm_fold_N (N.of_nat (4 * n))) as Hfold.
  rewrite Nat2N.id in Hfold.
  pose proof (outer_budget_N n Hq) as Hbud.
  assert (Hex : (Z.to_N (outer_scanB (4 * n))
                 <= Z.to_N (6 * 1024 * Z.of_nat n))%N).
  { apply (proj1 (Z2N.inj_le (outer_scanB (4 * n)) (6 * 1024 * Z.of_nat n)
                     ltac:(pose proof (outer_scanB_ge0 (4 * n)); lia)
                     ltac:(lia))).
    exact Hbud. }
  rewrite <- (Nat2N.id (Nat.pow 64 n)).
  apply (outer_Nto_nat_mono (lcm_upto (N.of_nat (4 * n)))
           (N.of_nat (Nat.pow 64 n))).
  apply (N.le_trans _ (N.pow 64%N (N.of_nat n))).
  - apply (outer_xfer_pow_base_le_N (lcm_upto (N.of_nat (4 * n)))
             (N.pow 64%N (N.of_nat n)) outer_B).
    + apply (N.le_trans _ (N.pow 2%N (Z.to_N (6 * 1024 * Z.of_nat n)))).
      * apply (N.le_trans _ (N.pow 2%N (Z.to_N (outer_scanB (4 * n))))).
        -- exact Hfold.
        -- apply N.pow_le_mono_r; [lia | exact Hex].
      * unfold outer_B.
        rewrite <- outer_xfer_N64.
        rewrite <- outer_pow_expo_mul.
        replace (Z.to_N (6 * 1024 * Z.of_nat n))
          with (6 * N.of_nat n * 1024)%N
          by (replace (6 * 1024 * Z.of_nat n)%Z
                with (Z.of_nat (6 * 1024 * n))
                by (rewrite !Nat2Z.inj_mul; lia);
              rewrite outer_ZtoN_of_nat; lia).
        apply N.le_refl.
    + unfold outer_B. lia.
  - rewrite outer_nat_pow_transfer. apply N.le_refl.
Qed.

(* ==================== Section 7. The two closing faces (G5-3) ==================== *)

Theorem outer_wall_full_of_psi :
  (forall n : nat, zzNatLeT 1 n ->
    rsiQleT (rsi_psi_ub n) (rsi_QofN n * rsil_c0)%Q) ->
  wall_S_rs12_form.
Proof.
  intros Hpsi n Hn3001.
  apply wallcp89_swap_transport.
  apply (outer_xfer_lcm64_N n).
  - lia.
  - apply Hpsi.
    unfold zzNatLeT.
    assert (Hleb : Nat.leb 1 (4 * n) = true) by (apply Nat.leb_le; lia).
    rewrite Hleb. exact tt.
Qed.

Theorem outer_lcm65_of_psi : forall n : nat, (1 <= n)%nat ->
  rsiQleT (rsi_psi_ub (4 * n)) (rsi_QofN (4 * n) * rsil_c0)%Q ->
  (lcm_upto (N.of_nat (4 * n)) <= N.pow 65%N (N.of_nat n))%N.
Proof.
  intros n Hn Hq.
  pose proof (outer_xfer_lcm64_N n Hn Hq) as Hx.
  apply hl_le_t_to_le in Hx.
  rewrite outer_hl_bridge in Hx.
  assert (H1 : (lcm_upto (N.of_nat (4 * n)) <= N.of_nat (Nat.pow 64 n))%N).
  { pose proof (cp89f_nat_inj_le (N.to_nat (lcm_upto (N.of_nat (4 * n))))
                   (Nat.pow 64 n) Hx) as Hx2.
    rewrite N2Nat.id in Hx2. exact Hx2. }
  apply (N.le_trans _ (N.of_nat (Nat.pow 64 n))).
  - exact H1.
  - rewrite outer_nat_pow_transfer.
    apply (outer_pow_le_mono_base 64%N 65%N (N.of_nat n)).
    lia.
Qed.

(* ==================== Section 8. Assumption audit ==================== *)

Print Assumptions outer_splice_psi.
Print Assumptions outer_budget_N.
Print Assumptions outer_lcm_jump.
Print Assumptions outer_lcm_fold_N.
Print Assumptions outer_xfer_lcm64_N.
Print Assumptions outer_wall_full_of_psi.
Print Assumptions outer_lcm65_of_psi.
