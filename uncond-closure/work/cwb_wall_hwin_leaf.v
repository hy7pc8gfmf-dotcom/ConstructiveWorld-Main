(* ===================================================================== *)
(* File        : cwb_wall_hwin_leaf.v                                    *)
(* Mission     : the Hwin window instance face of the psi ladder, the    *)
(*               carrier-2 antecedent consumed by psi_upper_all and      *)
(*               theorem_12 (crowns lines 77-79 and 117-118): for every  *)
(*               point m with 601 <= m <= 500000 the certified psi upper *)
(*               bracket carrier stays under the slope 1038829/1000000   *)
(*               times the point.  The proof extends the certified       *)
(*               600-form prefix recipe to the whole window in three     *)
(*               stages: the kernel-accepted witness hint marches of the *)
(*               certificate leaf pin the integer accumulator at every   *)
(*               window point; a per-point majorant lemma lifts the      *)
(*               integer units to the rational bracket carrier through   *)
(*               a strip-tagged per-prime pin; and the march soundness   *)
(*               induction composes the two with the certified prefix    *)
(*               bracket at 600.  The two half windows meet at 25600     *)
(*               through the certified range join.                       *)
(* Statements  : hwin_window : forall m, zzNatLeT 601 m -> zzNatLeT m    *)
(*               500000 -> rsiQleT (rsi_psi_ub m) (rsis_slope *          *)
(*               rsi_QofN m)%Q; supported by hwin_pin (the per-prime     *)
(*               pin over [2, 500001]), hwin_hint_majorant,              *)
(*               hwin_track_sound, hwin_half1, hwin_half2, and the       *)
(*               rational and integer passage helpers named below.       *)
(* Dependencies: cwb_rs_induct (carriers, unit kit, kernel march, ln2    *)
(*               and atanh carriers, prime_lnub); cwb_rs_induct_leaf_    *)
(*               prefix (psi_prefix_600); cwb_rs_induct_leaf_struct      *)
(*               (psiRange_join, rsis_slope); cwb_rs_induct_leaf_certs   *)
(*               (hint march kit, hints_00, hints_19, the two kernel     *)
(*               decisions and length pins); stdlib PeanoNat, Lia,       *)
(*               QArith, ZArith, Lqa, Znumtheory only.  The real-number  *)
(*               library, classical axioms and admits are all absent.    *)
(* References  : crowns cwb_rs_induct_leaf_crowns.v lines 77-79; prefix  *)
(*               leaf cwb_rs_induct_leaf_prefix.v; certificate leaf      *)
(*               cwb_rs_induct_leaf_certs.v (hint kit, decisions,        *)
(*               lengths, certificates); struct leaf                     *)
(*               cwb_rs_induct_leaf_struct.v psiRange_join.              *)
(* Build       : coqc -native-compiler no -q -Q <sandbox>/work ""        *)
(*               -Q <sandbox>/tailchain-20261125 ""                      *)
(*               -Q <sandbox>/confluence-base-20261125/zero-axiom-leaves *)
(*               "" -Q <sandbox>/s6-20261125 ""                          *)
(*               <sandbox>/work/kit/cwb_wall_hwin_leaf.v                 *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import ZArith.Znumtheory.
Require Import cwb_rs_induct.
Require Import cwb_rs_induct_leaf_prefix.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_induct_leaf_certs.
Import ListNotations.
Open Scope Q_scope.

(* ==================== Section 1. Rational passage kit ==================== *)

Lemma hwin_cQ_pos : (0 < rsi_cQ)%Q.
Proof. unfold rsi_cQ, Qlt. cbn [Qnum Qden]. lia. Qed.

Lemma hwin_8000000_pos : (0 < 8000000)%Q.
Proof. unfold Qlt. cbn. lia. Qed.

Lemma hwin_inv945_pos : (0 < / 945)%Q.
Proof. unfold Qlt, Qinv. cbn [Qnum Qden]. lia. Qed.

Lemma hwin_QofZ_le : forall a b : Z, (a <= b)%Z -> rsi_QofZ a <= rsi_QofZ b.
Proof.
  intros a b Hab. unfold rsi_QofZ, Qle. cbn [Qnum Qden].
  rewrite !Z.mul_1_r. exact Hab.
Qed.

Lemma hwin_QofZ_mul : forall a b : Z, rsi_QofZ (a * b) == rsi_QofZ a * rsi_QofZ b.
Proof.
  intros a b. unfold rsi_QofZ, Qmult, Qeq. cbn [Qnum Qden Pos.mul]. lia.
Qed.

Lemma hwin_Qmult_pos : forall x y : Q, (0 < x)%Q -> (0 < y)%Q -> (0 < x * y)%Q.
Proof.
  intros [nx dx] [ny dy] Hx Hy.
  unfold Qlt in *. cbn [Qnum Qden Qmult Pos.mul] in *.
  unfold Qlt. cbn [Qnum Qden Qmult Pos.mul].
  destruct nx; destruct ny; cbn in *; lia.
Qed.

Lemma hwin_Qinv_pos : forall x : Q, (0 < x)%Q -> (0 < / x)%Q.
Proof.
  intros [nx dx] Hx. unfold Qlt in Hx. unfold Qinv, Qlt.
  cbn [Qnum Qden] in *.
  destruct nx; cbn in *; lia.
Qed.

Lemma hwin_Qinv_mono : forall x y : Q, (0 < x)%Q -> (0 < y)%Q -> (x <= y)%Q ->
  (/ y <= / x)%Q.
Proof.
  intros x y Hx Hy Hxy.
  assert (Hx0 : (~ x == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0 x Hx); symmetry; exact Hz).
  assert (Hy0 : (~ y == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0 y Hy); symmetry; exact Hz).
  assert (Hz : (0 < x * y)%Q) by (apply hwin_Qmult_pos; assumption).
  apply (proj1 (Qmult_le_r (/ y) (/ x) (x * y) Hz)).
  assert (E1 : ((/ y) * (x * y) == x)%Q).
  { rewrite (Qmult_comm x y), Qmult_assoc, (Qmult_comm (/ y) y), (Qmult_inv_r y Hy0). lra. }
  assert (E2 : ((/ x) * (x * y) == y)%Q).
  { rewrite Qmult_assoc, (Qmult_comm (/ x) x), (Qmult_inv_r x Hx0). lra. }
  rewrite E1, E2. exact Hxy.
Qed.

Lemma hwin_zzZLeT_imp_le : forall a b : Z, zzZLeT a b -> (a <= b)%Z.
Proof.
  intros a b H. unfold zzZLeT in H.
  destruct (Z.leb a b) eqn:E.
  - exact (proj1 (Z.leb_le a b) E).
  - destruct H.
Qed.

(* ==================== Section 2. Prime scan, divisors, Euclid ==================== *)

Lemma hwin_prime_scan : forall p : Z, rsi_is_primeZ p = true ->
  (2 <= p)%Z /\ (forall d : Z, (2 <= d < p)%Z -> p mod d <> 0)%Z.
Proof.
  intros p Hp. unfold rsi_is_primeZ in Hp.
  apply andb_true_iff in Hp. destruct Hp as [H2 Hall].
  split.
  - exact (proj1 (Z.leb_le 2 p) H2).
  - intros d Hd.
    assert (Hin : In d (rsi_seqZ (Z.to_nat (p - 2)) 2)).
    { apply rsi_seqZ_all.
      replace (Z.of_nat (Z.to_nat (p - 2))) with (p - 2)%Z
        by (symmetry; apply Z2Nat.id; lia).
      split; [lia | lia]. }
    pose proof (proj1 (forallb_forall
      (fun d : Z => negb (Z.eqb (Z.modulo p d) 0))
      (rsi_seqZ (Z.to_nat (p - 2)) 2)) Hall d Hin) as Hf.
    apply negb_true_iff in Hf.
    intro Hmod. rewrite Hmod in Hf. discriminate Hf.
Qed.

Lemma hwin_prime_div : forall p d : Z, rsi_is_primeZ p = true ->
  (1 <= d <= p)%Z -> (d | p)%Z -> d = 1%Z \/ d = p%Z.
Proof.
  intros p d Hp Hb Hdv.
  destruct (Z.eq_dec d 1%Z) as [E1 | E1].
  - left. exact E1.
  - right.
    destruct (Z.eq_dec d p%Z) as [Ep | Ep].
    + exact Ep.
    + exfalso.
      destruct (hwin_prime_scan p Hp) as [_ Hscan].
      assert (Hdb : (2 <= d < p)%Z) by lia.
      specialize (Hscan d Hdb).
      apply Hscan. apply Zdivide_mod. exact Hdv.
Qed.

(* Euclid's lemma for the scan-prime carrier, through the certified
   Gauss factor lemma. *)
Lemma hwin_gauss : forall p x y : Z, rsi_is_primeZ p = true ->
  (p | x * y)%Z -> (p | x)%Z \/ (p | y)%Z.
Proof.
  intros p x y Hp Hm.
  destruct (hwin_prime_scan p Hp) as [H2 Hscan].
  destruct (Zdivide_dec p x) as [Hdx | Hdx].
  - left. exact Hdx.
  - right.
    assert (Hrel : rel_prime p x).
    { unfold rel_prime. apply Zis_gcd_intro.
      - exists p%Z. lia.
      - exists x%Z. lia.
      - intros z Hzp Hzx.
        destruct (Z.eq_dec z 0%Z) as [Ez | Ez].
        + exfalso. rewrite Ez in Hzp. unfold Z.divide in Hzp.
          destruct Hzp as [q Hq]. rewrite Zmult_0_r in Hq. lia.
        + destruct (Z_lt_le_dec z 0%Z) as [Hneg | Hpos].
          * assert (Hzopp : (- z | p)%Z) by (apply Zdivide_opp_l; exact Hzp).
            assert (Hzb2 : (1 <= - z <= p)%Z).
            { split.
              - lia.
              - apply (Zdivide_le (- z) p).
                + lia.
                + lia.
                + exact Hzopp. }
            destruct (hwin_prime_div p (- z) Hp Hzb2 Hzopp) as [E | E].
            -- exists (-1)%Z. rewrite <- E. lia.
            -- exfalso. apply Hdx. rewrite <- E. apply Zdivide_opp_l. exact Hzx.
          * assert (Hzb : (1 <= z <= p)%Z).
            { split.
              - lia.
              - apply (Zdivide_le z p).
                -- lia.
                -- lia.
                -- exact Hzp. }
            destruct (hwin_prime_div p z Hp Hzb Hzp) as [E | E].
            -- exists 1%Z. rewrite E. lia.
            -- exfalso. apply Hdx. rewrite E in Hzx. exact Hzx. }
    exact (Gauss p x y Hm Hrel).
Qed.

(* Euclid lifted along an exponent. *)
Lemma hwin_euclid_pow : forall (p b : Z) (m : nat), rsi_is_primeZ p = true ->
  (p | b ^ Z.of_nat m)%Z -> (p | b)%Z.
Proof.
  intros p b m Hp. induction m as [|m IH]; intros Hm.
  - cbn [Z.of_nat] in Hm. rewrite Z.pow_0_r in Hm.
    apply Z.divide_1_r in Hm. destruct Hm as [E | E].
    + exists b%Z. rewrite E, Zmult_1_r. reflexivity.
    + exists (- b)%Z. rewrite E. ring.
  - assert (Hexp : (Z.of_nat (S m) = Z.of_nat m + 1)%Z) by (cbn; lia).
    rewrite Hexp in Hm.
    assert (Hnm : (0 <= Z.of_nat m)%Z) by apply Nat2Z.is_nonneg.
    rewrite Z.pow_add_r in Hm by lia.
    rewrite Z.pow_1_r in Hm.
    destruct (hwin_gauss p (b ^ Z.of_nat m) b Hp Hm) as [Hd | Hd].
    + exact (IH Hd).
    + exact Hd.
Qed.

(* The kernel power match pins its point to a positive power of the
   candidate. *)
Lemma hwin_powmatch_gen : forall (fuel : nat) (p m acc : Z), (0 < p)%Z ->
  (1 <= acc)%Z -> rsi_powmatchZ fuel p m acc = true ->
  exists i : nat, (m = acc * p ^ Z.of_nat i)%Z.
Proof.
  induction fuel as [|f IH]; intros p m acc Hp Hacc Hm.
  - discriminate.
  - cbn [rsi_powmatchZ] in Hm.
    destruct (Z.compare acc m) eqn:E; cbn in Hm.
    + exists 0%nat. cbn [Z.of_nat]. rewrite Z.pow_0_r, Zmult_1_r.
      apply Z.compare_eq in E. symmetry. exact E.
    + assert (Haccp : (1 <= acc * p)%Z) by lia.
      destruct (IH p m (acc * p)%Z Hp Haccp Hm) as [i Hi].
      exists (S i)%nat.
      assert (HexpS : (Z.of_nat (S i) = Z.of_nat i + 1)%Z) by (cbn; lia).
      rewrite HexpS, Z.pow_add_r by lia.
      rewrite Z.pow_1_r, (Zmult_comm (p ^ Z.of_nat i)%Z p), Zmult_assoc. exact Hi.
    + discriminate.
Qed.

(* A divisor above one of a prime power is itself a power of the prime. *)
Lemma hwin_prime_pow_div : forall (p : Z) (j : nat) (a : Z), rsi_is_primeZ p = true ->
  (2 <= p)%Z -> (1 < a)%Z -> (a | p ^ Z.of_nat j)%Z ->
  exists i : nat, (1 <= i <= j)%nat /\ a = (p ^ Z.of_nat i)%Z.
Proof.
  intros p j. induction j as [|j IJ]; intros a Hp H2 Ha Hd.
  - cbn [Z.of_nat] in Hd. rewrite Z.pow_0_r in Hd.
    exfalso. apply Z.divide_1_r in Hd. destruct Hd; lia.
  - unfold Z.divide in Hd. destruct Hd as [q Hq].
    assert (Hexpj : (Z.of_nat (S j) = Z.of_nat j + 1)%Z) by (cbn; lia).
    rewrite Hexpj, Z.pow_add_r in Hq by lia.
    rewrite Z.pow_1_r in Hq.
    assert (Hpm : (p | a * q)%Z).
    { exists (p ^ Z.of_nat j)%Z.
      rewrite (Zmult_comm q%Z a%Z) in Hq.
      rewrite <- Hq, (Zmult_comm (p ^ Z.of_nat j)%Z p%Z). reflexivity. }
    destruct (hwin_gauss p a q Hp Hpm) as [Hda | Hdq].
    + unfold Z.divide in Hda. destruct Hda as [a1 Ha1].
      destruct (Z.eq_dec a1 1%Z) as [Ea1 | Ea1].
      * exists 1%nat. split.
        -- lia.
        -- rewrite Ea1 in Ha1. rewrite Zmult_1_l in Ha1.
           rewrite Ha1, Z.pow_1_r. reflexivity.
      * assert (Hp1 : (0 < p)%Z) by lia.
        assert (Ha1gt : (1 < a1)%Z) by nia.
        assert (Hred : (a1 | p ^ Z.of_nat j)%Z).
        { rewrite Ha1 in Hq.
          rewrite Zmult_assoc in Hq.
          apply Z.mul_cancel_r in Hq.
          - exists q%Z. rewrite Hq. ring.
          - lia. }
        destruct (IJ a1 Hp H2 Ha1gt Hred) as [i [Hib Haip]].
        exists (S i)%nat. split.
        -- lia.
        -- rewrite Ha1, Haip.
           assert (Hexps : (Z.of_nat (S i) = Z.of_nat i + 1)%Z) by (cbn; lia).
           rewrite Hexps, Z.pow_add_r by lia.
           rewrite Z.pow_1_r, (Zmult_comm (p ^ Z.of_nat i)%Z p%Z). ring.
    + unfold Z.divide in Hdq. destruct Hdq as [q1 Hq1].
      rewrite Hq1 in Hq.
      rewrite <- Zmult_assoc, (Zmult_comm p%Z a%Z), Zmult_assoc in Hq.
      assert (Hpn0 : (p <> 0)%Z) by lia.
      assert (Hq2 : (p ^ Z.of_nat j = q1 * a)%Z).
      { apply (proj1 (Z.mul_cancel_r (p ^ Z.of_nat j) (q1 * a)%Z p Hpn0)).
        exact Hq. }
      destruct (IJ a Hp H2 Ha (ex_intro _ q1%Z Hq2)) as [i [Hib Haip]].
      exists i. split.
      * lia.
      * exact Haip.
Qed.

(* ==================== Section 3. The strip-tagged per-prime pin ==================== *)

(* The ln 2 upper carrier frozen once as a literal. *)
Definition hwin_ln2hi_lit : Q := Eval vm_compute in rsi_ln2_hi.

(* The shallow certified majorant of the depth-20 artanh carrier: the
   four leading artanh terms plus the geometric tail over the
   reciprocals, whose quotient keeps the strip-tag decisions small. *)
Definition hwin_B20p (t : Q) : Q :=
  t + t * t * t * rsi_recipQ 2 + t * t * t * t * t * rsi_recipQ 4
    + t * t * t * t * t * t * t * rsi_recipQ 6
    + rsi_qpow_nat t 9 * rsi_recipQ 8 * / (1 - rsi_qpow_nat t 2).

(* The rational power kit. *)
Lemma hwin_qpow_mono : forall (s t : Q) (k : nat), (0 <= s)%Q -> (s <= t)%Q ->
  rsi_qpow_nat s k <= rsi_qpow_nat t k.
Proof.
  intros s t k Hs Hst. induction k as [|k IH].
  - cbn [rsi_qpow_nat]. apply Qle_refl.
  - cbn [rsi_qpow_nat]. apply (Qmult_le_compat_nonneg s t (rsi_qpow_nat s k) (rsi_qpow_nat t k));
      [lra | split; [apply rsi_qpow_nat_pos; exact Hs | exact IH]].
Qed.

Lemma hwin_qpow_le1 : forall (k : nat) (t : Q), (0 <= t <= 1)%Q ->
  rsi_qpow_nat t k <= 1.
Proof.
  induction k as [|k IH]; intros t Ht.
  - cbn [rsi_qpow_nat]. apply Qle_refl.
  - cbn [rsi_qpow_nat].
    apply (Qmult_le_compat_nonneg t 1 (rsi_qpow_nat t k) 1);
      [lra | split; [apply rsi_qpow_nat_pos; lra | exact (IH t Ht)]].
Qed.

Lemma hwin_qpow_add : forall (x : Q) (m k : nat),
  rsi_qpow_nat x (m + k) == rsi_qpow_nat x m * rsi_qpow_nat x k.
Proof.
  intros x m k. induction k as [|k IH].
  - rewrite Nat.add_0_r. cbn [rsi_qpow_nat]. lra.
  - replace (m + S k)%nat with (S (m + k))%nat by lia.
    cbn [rsi_qpow_nat] in *. rewrite IH. lra.
Qed.

Lemma hwin_geo_id : forall (x : Q) (k : nat),
  (1 - x) * rsi_sumf0 (fun i => rsi_qpow_nat x i) k == 1 - rsi_qpow_nat x k.
Proof.
  intros x k. induction k as [|k IH].
  - cbn [rsi_sumf0 rsi_qpow_nat]. lra.
  - cbn [rsi_sumf0 rsi_qpow_nat] in *. lra.
Qed.

Lemma hwin_sumf0_scal : forall (C : Q) (g : nat -> Q) (k : nat),
  rsi_sumf0 (fun i => C * g i) k == C * rsi_sumf0 g k.
Proof.
  intros C g k. induction k as [|k IH].
  - cbn [rsi_sumf0]. ring.
  - cbn [rsi_sumf0] in *. rewrite IH. ring.
Qed.

Lemma hwin_sumf0_split : forall (f : nat -> Q) (K D : nat),
  rsi_sumf0 f (K + D) == rsi_sumf0 f K + rsi_sumf0 (fun i => f (K + i)%nat) D.
Proof.
  intros f K D. induction D as [|D IH].
  - rewrite Nat.add_0_r. cbn [rsi_sumf0]. lra.
  - replace (K + S D)%nat with (S (K + D))%nat by lia.
    cbn [rsi_sumf0] in *. rewrite IH. lra.
Qed.

Lemma hwin_atanh_sumf : forall (K : nat) (t : Q),
  rsi_atanhQ_sum K t == rsi_sumf0 (fun j => rsi_qpow_nat t (2*j+1) * rsi_recipQ (2*j)) K.
Proof.
  intros K t. induction K as [|K IH].
  - reflexivity.
  - cbn [rsi_sumf0] in *.
    rewrite (Qred_correct (rsi_atanhQ_sum K t
             + rsi_qpow_nat t (2*K+1) * rsi_recipQ (2*K))).
    rewrite IH. lra.
Qed.

Lemma hwin_recipQ_mono : forall a b : nat, (a <= b)%nat -> rsi_recipQ b <= rsi_recipQ a.
Proof.
  intros a b Hab.
  apply (hwin_Qinv_mono (rsi_QofN (S a)) (rsi_QofN (S b))).
  - apply rsi_QofN_lt.
  - apply rsi_QofN_lt.
  - unfold rsi_QofN, Qle. cbn [Qnum Qden Z.of_nat]. lia.
Qed.

(* The certified tail bound of the depth-20 artanh carrier: everything
   past the four leading terms sits under the depth-9 geometric
   quotient. *)
Lemma hwin_tail16_le : forall t : Q, (0 <= t)%Q -> (t < 1)%Q ->
  rsi_sumf0 (fun i => rsi_qpow_nat t (2*(4+i)+1) * rsi_recipQ (2*(4+i))) 16
  <= rsi_sumf0 (fun i => (rsi_qpow_nat t 9 * rsi_recipQ 8) * rsi_qpow_nat t (2*i)) 16.
Proof.
  intros t Ht Ht1.
  apply rsi_sumf0_mono.
  intros k.
  replace (2*(4+k)+1)%nat with (9 + 2*k)%nat by lia.
  replace (2*(4+k))%nat with (8 + 2*k)%nat by lia.
  rewrite hwin_qpow_add.
  assert (Eperm : ((rsi_qpow_nat t 9 * rsi_qpow_nat t (2*k)) * rsi_recipQ (8 + 2*k)
            == (rsi_qpow_nat t 9 * rsi_recipQ (8 + 2*k)) * rsi_qpow_nat t (2*k))%Q) by ring.
  rewrite Eperm.
  apply (Qmult_le_compat_nonneg (rsi_qpow_nat t 9 * rsi_recipQ (8 + 2*k))
           (rsi_qpow_nat t 9 * rsi_recipQ 8)
           (rsi_qpow_nat t (2*k)) (rsi_qpow_nat t (2*k))).
  - split.
    + apply Qmult_le_0_compat; [apply rsi_qpow_nat_pos; assumption | apply rsi_recipQ_pos].
    + apply (Qmult_le_compat_nonneg (rsi_qpow_nat t 9) (rsi_qpow_nat t 9)
               (rsi_recipQ (8 + 2*k)) (rsi_recipQ 8)).
      * split.
        -- apply rsi_qpow_nat_pos; assumption.
        -- apply Qle_refl.
      * split.
        -- apply rsi_recipQ_pos.
        -- exact (hwin_recipQ_mono 8 (8 + 2*k)%nat ltac:(lia)).
  - split.
    + apply rsi_qpow_nat_pos; assumption.
    + apply Qle_refl.
Qed.
