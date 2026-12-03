(* ===================================================================== *)
(* File        : cwb_wall_hstep_strip.v                                  *)
(* Mission     : prime-power alignment and full-range B = 512 dyadic     *)
(*               strip pin for the Chebyshev psi upper-bound recurrence. *)
(*               Aligns the Z-layer prime-power detector rsi_baseZ with  *)
(*               the nat-layer von Mangoldt carrier Lambda, certifies    *)
(*               all 512 dyadic strips r in [0, 511] at scale            *)
(*               c_strip = 693200 / 1000000 via 32-bit rounded-up and    *)
(*               rounded-down squaring certificates plus cleared-        *)
(*               denominator integer B20p checks in eight 64-entry       *)
(*               vm_compute chunks, and exports the unconditional        *)
(*               per-prime logarithm upper bound hstep_prime_lnub_B for  *)
(*               every integer p >= 2.                                   *)
(* Statements  : hstep_is_primeZ_to_nat, hstep_baseZ_spec_pow,           *)
(*               hstep_baseZ_to_Lambda, hstep_B, hstep_c_strip,          *)
(*               hstep_strip_check, hstep_check_all, hstep_strip_table,  *)
(*               hstep_strip_table_len, hstep_strips_ok,                 *)
(*               hstep_strip_apply, hstep_prime_lnub_B.                  *)
(* Dependencies: Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*               Lia, Lqa; cwb_rs_induct (rsi_is_primeZ, rsi_baseZ,      *)
(*               rsi_powmatchZ, rsi_tq_p, rsi_prime_lnub, rsi_ln2_hi,    *)
(*               rsi_ln2_ub_pin, rsi_QofZ, zzBoolT, order bridges);      *)
(*               cwb_rs_weighted (is_prime_b, Lambda, rsTL_lambda_pow);  *)
(*               cwb_wall_hwin_leaf (hwin_prime_scan, hwin_strip_t,      *)
(*               hwin_B20p, hwin_B20p_mono, hwin_carrier_le,             *)
(*               hwin_QofZ_le, hwin_QofZ_mul, hwin_Qmult_pos).           *)
(* Constructivity: pure constructive logic over nat, Z, positive, Q;     *)
(*               zero Reals or classical imports, zero Axiom, Parameter, *)
(*               Admitted, admit, vm_cast_no_check, or                   *)
(*               native_cast_no_check; transparent Defined throughout.   *)
(* ===================================================================== *)

From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct.
Require Import cwb_rs_weighted.
Require Import cwb_wall_hwin_leaf.

(* ==================== Section 1: prime-power alignment (rsi_baseZ -> Lambda) ==================== *)

Lemma hstep_is_primeZ_to_nat : forall p : Z,
  rsi_is_primeZ p = true ->
  (2 <= p)%Z /\ is_prime_b (Z.to_nat p) = true.
Proof.
  intros p Hp.
  destruct (hwin_prime_scan p Hp) as [Hp2 Hscan].
  split; [exact Hp2 |].
  assert (Hp2n : (2 <= Z.to_nat p)%nat).
  { apply (proj2 (Nat2Z.inj_le 2 (Z.to_nat p))).
    rewrite Z2Nat.id by lia. change (Z.of_nat 2) with 2%Z. lia. }
  unfold is_prime_b.
  apply Bool.andb_true_iff.
  split.
  - apply Nat.leb_le. exact Hp2n.
  - apply forallb_forall.
    intros d Hin.
    apply in_seq in Hin.
    apply Bool.negb_true_iff.
    apply Nat.eqb_neq.
    intro Hmod.
    assert (Hd_rng : (2 <= Z.of_nat d < p)%Z).
    { pose proof (proj1 (Nat2Z.inj_le 2 d) (proj1 Hin)) as Hd2.
      change (Z.of_nat 2) with 2%Z in Hd2.
      assert (Hlt : (d < Z.to_nat p)%nat) by lia.
      pose proof (proj1 (Nat2Z.inj_lt d (Z.to_nat p)) Hlt) as Hdp.
      rewrite Z2Nat.id in Hdp by lia. lia. }
    apply (Hscan (Z.of_nat d) Hd_rng).
    assert (HmodZ : (Z.of_nat (Z.to_nat p mod d) = 0)%Z)
      by (rewrite Hmod; reflexivity).
    rewrite Nat2Z.inj_mod in HmodZ by lia.
    rewrite Z2Nat.id in HmodZ by lia.
    exact HmodZ.
Defined.

Lemma hstep_powmatchZ_hit_ge1 : forall (fuel : nat) (p m : Z) (j : nat),
  (2 <= p)%Z -> (1 <= j)%nat ->
  rsi_powmatchZ fuel p m (Z.pow p (Z.of_nat j)) = true ->
  exists k : nat, (1 <= k)%nat /\ m = Z.pow p (Z.of_nat k).
Proof.
  induction fuel as [| f IH]; intros p m j Hp Hj Hmatch.
  - discriminate.
  - cbn [rsi_powmatchZ] in Hmatch.
    destruct (Z.compare (Z.pow p (Z.of_nat j)) m) eqn:E.
    + exists j. split; [exact Hj | symmetry; apply Z.compare_eq; exact E].
    + apply (IH p m (S j) Hp ltac:(lia)).
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite Z.mul_comm. exact Hmatch.
    + discriminate.
Defined.

Lemma hstep_baseZ_spec_pow : forall (m : nat) (p : Z),
  rsi_baseZ m = Some p ->
  (2 <= p)%Z /\ is_prime_b (Z.to_nat p) = true /\
  exists k : nat, (1 <= k)%nat /\ m = Nat.pow (Z.to_nat p) k.
Proof.
  intros m p Hbase.
  unfold rsi_baseZ in Hbase.
  destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Em.
  - injection Hbase as Heq. subst p.
    destruct (hstep_is_primeZ_to_nat (Z.of_nat m) Em) as [Hm2 Hpr].
    split; [exact Hm2 | split; [exact Hpr |]].
    exists 1%nat. split; [lia |].
    rewrite Nat2Z.id, Nat.pow_1_r. reflexivity.
  - apply find_some in Hbase.
    destruct Hbase as [_ Hpred].
    apply Bool.andb_true_iff in Hpred.
    destruct Hpred as [Hpow HprZ].
    destruct (hstep_is_primeZ_to_nat p HprZ) as [Hp2 HprN].
    split; [exact Hp2 | split; [exact HprN |]].
    assert (Hpow1 : rsi_powmatchZ (S m) p (Z.of_nat m) (Z.pow p (Z.of_nat 1)) = true).
    { change (Z.of_nat 1) with 1%Z. rewrite Z.pow_1_r. exact Hpow. }
    destruct (hstep_powmatchZ_hit_ge1 (S m) p (Z.of_nat m) 1 Hp2 ltac:(lia) Hpow1)
      as [k [Hk1 Hmk]].
    exists k. split; [exact Hk1 |].
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_pow, Z2Nat.id by lia.
    exact Hmk.
Defined.

Lemma hstep_baseZ_to_Lambda : forall (m : nat) (p : Z),
  rsi_baseZ m = Some p -> (2 <= p)%Z /\ Lambda m = Z.to_nat p.
Proof.
  intros m p Hbase.
  destruct (hstep_baseZ_spec_pow m p Hbase) as [Hp2 [HprN [k [Hk1 Hmk]]]].
  split; [exact Hp2 |].
  rewrite Hmk.
  apply rsTL_lambda_pow; [exact HprN | | exact Hk1].
  apply (proj2 (Nat2Z.inj_le 2 (Z.to_nat p))).
  rewrite Z2Nat.id by lia. change (Z.of_nat 2) with 2%Z. lia.
Defined.

(* ==================== Section 2: B = 512 dyadic strip verifier ==================== *)

Definition hstep_B : Z := 512%Z.
Definition hstep_c_strip : Q := Qmake 693200 1000000.

Lemma hstep_strip_div_bounds : forall x d : Z,
  (0 < d)%Z -> ((x / d) * d <= x < (x / d + 1) * d)%Z.
Proof.
  intros x d Hd.
  pose proof (Z.div_mod x d ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x d Hd) as [Hm0 Hm1].
  split.
  - rewrite Z.mul_comm. lia.
  - rewrite Z.mul_add_distr_r, Z.mul_1_l, Z.mul_comm. lia.
Defined.

(* ---- 32-bit rounded-up / rounded-down squaring certificates for x^512 ---- *)

Definition hstep_norm32_up (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in ((Z.shiftr m sh + 1)%Z, sh).

Definition hstep_norm32_dn (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in (Z.shiftr m sh, sh).

Lemma hstep_norm32_up_spec : forall m : Z,
  (0 <= m)%Z ->
  match hstep_norm32_up m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m <= m' * Z.pow 2 sh)%Z
  end.
Proof.
  intros m Hm. unfold hstep_norm32_up. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (hstep_strip_div_bounds m (Z.pow 2 sh) Hp2) as [_ Hhi].
    lia.
Defined.

Lemma hstep_norm32_dn_spec : forall m : Z,
  (0 <= m)%Z ->
  match hstep_norm32_dn m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m' * Z.pow 2 sh <= m)%Z
  end.
Proof.
  intros m Hm. unfold hstep_norm32_dn. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (hstep_strip_div_bounds m (Z.pow 2 sh) Hp2) as [Hlo _].
    lia.
Defined.

Fixpoint hstep_sq_up (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match hstep_norm32_up (m * m)%Z with
      | (m', sh) => hstep_sq_up k' m' (2 * s + sh)%Z
      end
  end.

Fixpoint hstep_sq_dn (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match hstep_norm32_dn (m * m)%Z with
      | (m', sh) => hstep_sq_dn k' m' (2 * s + sh)%Z
      end
  end.

Lemma hstep_sq_up_spec : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (x <= m * Z.pow 2 s)%Z ->
  match hstep_sq_up k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ Z.pow x (Z.pow 2 (Z.of_nat k)) <= mf * Z.pow 2 sf)%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [hstep_sq_up].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [hstep_sq_up].
    pose proof (hstep_norm32_up_spec (m * m)%Z ltac:(nia)) as Hn.
    destruct (hstep_norm32_up (m * m)%Z) as [m' sh] eqn:En.
    try rewrite En in Hn.
    destruct Hn as [Hm' [Hsh Hmn]].
    assert (Hx2 : (x * x <= m' * Z.pow 2 (2 * s + sh))%Z).
    { assert (H1 : (x * x <= (m * m) * Z.pow 2 (2 * s))%Z).
      { replace (2 * s)%Z with (s + s)%Z by lia.
        rewrite Z.pow_add_r by lia.
        replace (m * m * (Z.pow 2 s * Z.pow 2 s))%Z
          with ((m * Z.pow 2 s) * (m * Z.pow 2 s))%Z by ring.
        apply Z.mul_le_mono_nonneg; assumption. }
      apply (Z.le_trans _ _ _ H1).
      rewrite (Z.pow_add_r 2 (2 * s)%Z sh) by lia.
      replace (m' * (Z.pow 2 (2 * s) * Z.pow 2 sh))%Z
        with ((m' * Z.pow 2 sh) * Z.pow 2 (2 * s))%Z by ring.
      pose proof (Z.pow_nonneg 2 (2 * s)%Z ltac:(lia)) as Hp2s.
      nia. }
    pose proof (IH (x * x)%Z m' (2 * s + sh)%Z ltac:(nia) Hm' ltac:(lia) Hx2) as Hrec.
    destruct (hstep_sq_up k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
    try rewrite Ef in Hrec.
    destruct Hrec as [Hmf [Hsf Hfin]].
    split; [exact Hmf | split; [exact Hsf |]].
    assert (Hpow_eq : Z.pow x (Z.pow 2 (Z.of_nat (S k'))) = Z.pow (x * x) (Z.pow 2 (Z.of_nat k'))).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      set (e := Z.pow 2 (Z.of_nat k')).
      assert (He0 : (0 <= e)%Z) by (unfold e; apply Z.pow_nonneg; lia).
      replace (2 * e)%Z with (e + e)%Z by lia.
      rewrite Z.pow_add_r by exact He0.
      rewrite Z.pow_mul_l. reflexivity. }
    rewrite Hpow_eq. exact Hfin.
Defined.

Lemma hstep_sq_dn_spec : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (m * Z.pow 2 s <= x)%Z ->
  match hstep_sq_dn k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ mf * Z.pow 2 sf <= Z.pow x (Z.pow 2 (Z.of_nat k)))%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [hstep_sq_dn].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [hstep_sq_dn].
    pose proof (hstep_norm32_dn_spec (m * m)%Z ltac:(nia)) as Hn.
    destruct (hstep_norm32_dn (m * m)%Z) as [m' sh] eqn:En.
    try rewrite En in Hn.
    destruct Hn as [Hm' [Hsh Hmn]].
    assert (Hx2 : (m' * Z.pow 2 (2 * s + sh) <= x * x)%Z).
    { assert (H1 : (m' * Z.pow 2 (2 * s + sh) <= (m * m) * Z.pow 2 (2 * s))%Z).
      { rewrite (Z.pow_add_r 2 (2 * s)%Z sh) by lia.
        replace (m' * (Z.pow 2 (2 * s) * Z.pow 2 sh))%Z
          with ((m' * Z.pow 2 sh) * Z.pow 2 (2 * s))%Z by ring.
        pose proof (Z.pow_nonneg 2 (2 * s)%Z ltac:(lia)) as Hp2s.
        nia. }
      apply (Z.le_trans _ _ _ H1).
      replace (2 * s)%Z with (s + s)%Z by lia.
      rewrite Z.pow_add_r by lia.
      replace (m * m * (Z.pow 2 s * Z.pow 2 s))%Z
        with ((m * Z.pow 2 s) * (m * Z.pow 2 s))%Z by ring.
      pose proof (Z.pow_nonneg 2 s ltac:(lia)) as Hps.
      apply Z.mul_le_mono_nonneg; nia. }
    pose proof (IH (x * x)%Z m' (2 * s + sh)%Z ltac:(nia) Hm' ltac:(lia) Hx2) as Hrec.
    destruct (hstep_sq_dn k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
    try rewrite Ef in Hrec.
    destruct Hrec as [Hmf [Hsf Hfin]].
    split; [exact Hmf | split; [exact Hsf |]].
    assert (Hpow_eq : Z.pow x (Z.pow 2 (Z.of_nat (S k'))) = Z.pow (x * x) (Z.pow 2 (Z.of_nat k'))).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      set (e := Z.pow 2 (Z.of_nat k')).
      assert (He0 : (0 <= e)%Z) by (unfold e; apply Z.pow_nonneg; lia).
      replace (2 * e)%Z with (e + e)%Z by lia.
      rewrite Z.pow_add_r by exact He0.
      rewrite Z.pow_mul_l. reflexivity. }
    rewrite Hpow_eq. exact Hfin.
Defined.

Definition hstep_pow512_check (r N D : Z) : bool :=
  match hstep_sq_up 9%nat D 0%Z, hstep_sq_dn 9%nat N 0%Z with
  | (mD, sD), (mN, sN) =>
      let eL := (r + 1 + sD)%Z in
      if Z.leb sN eL then Z.leb (Z.shiftl mD (eL - sN)%Z) mN
      else Z.leb mD (Z.shiftl mN (sN - eL)%Z)
  end.

Lemma hstep_pow512_check_sound : forall r N D : Z,
  (0 <= r)%Z -> (0 <= N)%Z -> (0 <= D)%Z ->
  hstep_pow512_check r N D = true ->
  (Z.pow 2 (r + 1) * Z.pow D hstep_B <= Z.pow N hstep_B)%Z.
Proof.
  intros r N D Hr HN HD Hchk.
  unfold hstep_pow512_check in Hchk.
  assert (HD0 : (D <= D * Z.pow 2 0)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  assert (HN0 : (N * Z.pow 2 0 <= N)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  pose proof (hstep_sq_up_spec 9%nat D D 0%Z HD HD ltac:(lia) HD0) as Hup.
  pose proof (hstep_sq_dn_spec 9%nat N N 0%Z HN HN ltac:(lia) HN0) as Hdn.
  destruct (hstep_sq_up 9%nat D 0%Z) as [mD sD] eqn:Eup.
  try rewrite Eup in Hup. try rewrite Eup in Hchk.
  destruct (hstep_sq_dn 9%nat N 0%Z) as [mN sN] eqn:Edn.
  try rewrite Edn in Hdn. try rewrite Edn in Hchk.
  destruct Hup as [HmD [HsD HDle]].
  destruct Hdn as [HmN [HsN HNle]].
  change (Z.pow 2 (Z.of_nat 9)) with hstep_B in HDle, HNle.
  cbv zeta in Hchk.
  set (eL := (r + 1 + sD)%Z) in *.
  assert (Hmid : (mD * Z.pow 2 eL <= mN * Z.pow 2 sN)%Z).
  { destruct (Z.leb sN eL) eqn:Ecmp.
    - apply Z.leb_le in Ecmp. apply Z.leb_le in Hchk.
      rewrite Z.shiftl_mul_pow2 in Hchk by lia.
      replace eL with ((eL - sN) + sN)%Z by lia.
      rewrite Z.pow_add_r by lia.
      rewrite Z.mul_assoc.
      pose proof (Z.pow_nonneg 2 sN ltac:(lia)) as Hp. nia.
    - apply Z.leb_gt in Ecmp. apply Z.leb_le in Hchk.
      rewrite Z.shiftl_mul_pow2 in Hchk by lia.
      replace sN with ((sN - eL) + eL)%Z by lia.
      rewrite Z.pow_add_r by lia.
      rewrite Z.mul_assoc.
      pose proof (Z.pow_nonneg 2 eL ltac:(unfold eL; lia)) as Hp. nia. }
  apply (Z.le_trans _ (Z.pow 2 (r + 1) * (mD * Z.pow 2 sD))%Z).
  - pose proof (Z.pow_nonneg 2 (r + 1)%Z ltac:(lia)) as Hp. nia.
  - apply (Z.le_trans _ (mN * Z.pow 2 sN)%Z); [| exact HNle].
    assert (HeqL : (Z.pow 2 (r + 1) * (mD * Z.pow 2 sD) = mD * Z.pow 2 eL)%Z).
    { unfold eL. rewrite (Z.pow_add_r 2 (r + 1)%Z sD) by lia. ring. }
    rewrite HeqL. exact Hmid.
Defined.

(* ---- cleared-denominator exact integer B20p verifier ---- *)

Definition hstep_b20p_num (N D : Z) : Z :=
  let a := (N - D)%Z in
  let b := (N + D)%Z in
  let a2 := (a * a)%Z in
  let b2 := (b * b)%Z in
  let diff := (b2 - a2)%Z in
  let a3 := (a2 * a)%Z in
  let a5 := (a3 * a2)%Z in
  let a7 := (a5 * a2)%Z in
  let a9 := (a7 * a2)%Z in
  let b4 := (b2 * b2)%Z in
  let b6 := (b4 * b2)%Z in
  (diff * (315 * a * b6 + 105 * a3 * b4 + 63 * a5 * b2 + 45 * a7) + 35 * a9)%Z.

Definition hstep_b20p_den (N D : Z) : Z :=
  let a := (N - D)%Z in
  let b := (N + D)%Z in
  let a2 := (a * a)%Z in
  let b2 := (b * b)%Z in
  let diff := (b2 - a2)%Z in
  let b4 := (b2 * b2)%Z in
  let b6 := (b4 * b2)%Z in
  let b7 := (b6 * b)%Z in
  (315 * b7 * diff)%Z.

Definition hstep_b20p_check (r N D : Z) : bool :=
  let a := (N - D)%Z in
  let b := (N + D)%Z in
  let a2 := (a * a)%Z in
  let b2 := (b * b)%Z in
  let diff := (b2 - a2)%Z in
  let a3 := (a2 * a)%Z in
  let a5 := (a3 * a2)%Z in
  let a7 := (a5 * a2)%Z in
  let a9 := (a7 * a2)%Z in
  let b4 := (b2 * b2)%Z in
  let b6 := (b4 * b2)%Z in
  let b7 := (b6 * b)%Z in
  let num := (diff * (315 * a * b6 + 105 * a3 * b4 + 63 * a5 * b2 + 45 * a7) + 35 * a9)%Z in
  let den := (315 * b7 * diff)%Z in
  Z.leb (5120000 * num)%Z ((r + 1) * 3466 * den)%Z.

Lemma hstep_b20p_check_eq : forall r N D : Z,
  hstep_b20p_check r N D =
  Z.leb (5120000 * hstep_b20p_num N D)%Z ((r + 1) * 3466 * hstep_b20p_den N D)%Z.
Proof. intros r N D. reflexivity. Defined.

Lemma hstep_QofZ_sub : forall a b : Z,
  (rsi_QofZ (a - b)%Z == rsi_QofZ a - rsi_QofZ b)%Q.
Proof.
  intros a b. unfold rsi_QofZ, Qminus, Qplus, Qopp, Qeq.
  cbn [Qnum Qden Pos.mul]. lia.
Defined.

Lemma hstep_b20p_alg : forall A B : Q,
  (~ B == 0)%Q -> (~ (B * B - A * A == 0))%Q ->
  (hwin_B20p (A / B)
   == ((B * B - A * A)
       * (315 * A * (B * B * (B * B) * (B * B))
          + 105 * (A * A * A) * (B * B * (B * B))
          + 63 * (A * A * A * (A * A)) * (B * B)
          + 45 * (A * A * A * (A * A) * (A * A)))
       + 35 * (A * A * A * (A * A) * (A * A) * (A * A)))
      / (315 * (B * B * (B * B) * (B * B) * B) * (B * B - A * A)))%Q.
Proof.
  intros A B HBnz HDiffnz.
  assert (H1t2 : (1 - rsi_qpow_nat (A / B) 2 == (B * B - A * A) / (B * B))%Q).
  { cbn [rsi_qpow_nat]. field. exact HBnz. }
  unfold hwin_B20p.
  rewrite H1t2.
  cbn [rsi_qpow_nat].
  unfold rsi_recipQ, rsi_QofN.
  change (Z.of_nat 3) with 3%Z.
  change (Z.of_nat 5) with 5%Z.
  change (Z.of_nat 7) with 7%Z.
  change (Z.of_nat 9) with 9%Z.
  field.
  repeat split; try exact HBnz; try exact HDiffnz;
    try (intro Hc; unfold Qeq in Hc; cbn in Hc; lia).
Defined.

Lemma hstep_b20p_den_pos : forall N D : Z,
  (0 < D)%Z -> (D <= N)%Z -> (0 < hstep_b20p_den N D)%Z.
Proof.
  intros N D HD HDN.
  unfold hstep_b20p_den. cbv zeta.
  assert (Hb : (0 < N + D)%Z) by lia.
  assert (Hdiff : ((N + D) * (N + D) - (N - D) * (N - D) = 4 * N * D)%Z) by ring.
  assert (Hdiffp : (0 < (N + D) * (N + D) - (N - D) * (N - D))%Z) by (rewrite Hdiff; nia).
  assert (Hb2 : (0 < (N + D) * (N + D))%Z) by (apply Z.mul_pos_pos; exact Hb).
  assert (Hb4 : (0 < ((N + D) * (N + D)) * ((N + D) * (N + D)))%Z) by (apply Z.mul_pos_pos; exact Hb2).
  assert (Hb6 : (0 < (((N + D) * (N + D)) * ((N + D) * (N + D))) * ((N + D) * (N + D)))%Z)
    by (apply Z.mul_pos_pos; assumption).
  assert (Hb7 : (0 < ((((N + D) * (N + D)) * ((N + D) * (N + D))) * ((N + D) * (N + D))) * (N + D))%Z)
    by (apply Z.mul_pos_pos; assumption).
  apply Z.mul_pos_pos; [apply Z.mul_pos_pos; [lia | exact Hb7] | exact Hdiffp].
Defined.

Lemma hstep_b20p_eq_Q : forall N D : Z,
  (0 < D)%Z -> (D <= N)%Z ->
  (hwin_B20p (hwin_strip_t N D)
   == rsi_QofZ (hstep_b20p_num N D) / rsi_QofZ (hstep_b20p_den N D))%Q.
Proof.
  intros N D HD HDN.
  set (a := (N - D)%Z).
  set (b := (N + D)%Z).
  assert (Hbpos : (0 < b)%Z) by (unfold b; lia).
  assert (Hdiffpos : (0 < b * b - a * a)%Z).
  { unfold a, b.
    assert (Heq : ((N + D) * (N + D) - (N - D) * (N - D) = 4 * N * D)%Z) by ring.
    rewrite Heq. nia. }
  assert (HBnz : (~ rsi_QofZ b == 0)%Q).
  { intro Hz. unfold rsi_QofZ, Qeq in Hz. cbn [Qnum Qden] in Hz. lia. }
  assert (HDiffnz : (~ (rsi_QofZ b * rsi_QofZ b - rsi_QofZ a * rsi_QofZ a == 0))%Q).
  { intro Hz.
    rewrite <- !hwin_QofZ_mul, <- hstep_QofZ_sub in Hz.
    unfold rsi_QofZ, Qeq in Hz. cbn [Qnum Qden] in Hz. lia. }
  unfold hwin_strip_t. fold a b.
  rewrite (hstep_b20p_alg (rsi_QofZ a) (rsi_QofZ b) HBnz HDiffnz).
  unfold hstep_b20p_num, hstep_b20p_den. cbv zeta.
  fold a b.
  repeat (rewrite rsi_QofZ_add_eq || rewrite hstep_QofZ_sub || rewrite hwin_QofZ_mul).
  change (rsi_QofZ 315%Z) with (315 # 1)%Q.
  change (rsi_QofZ 105%Z) with (105 # 1)%Q.
  change (rsi_QofZ 63%Z) with (63 # 1)%Q.
  change (rsi_QofZ 45%Z) with (45 # 1)%Q.
  change (rsi_QofZ 35%Z) with (35 # 1)%Q.
  reflexivity.
Defined.

Lemma hstep_b20p_check_sound : forall r N D : Z,
  (0 < D)%Z -> (D <= N)%Z ->
  hstep_b20p_check r N D = true ->
  (2 * hwin_B20p (hwin_strip_t N D)
   <= rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q.
Proof.
  intros r N D HD HDN Hchk.
  rewrite hstep_b20p_check_eq in Hchk.
  apply Z.leb_le in Hchk.
  rewrite (hstep_b20p_eq_Q N D HD HDN).
  pose proof (hstep_b20p_den_pos N D HD HDN) as Hdenp.
  assert (HdenQ : (0 < rsi_QofZ (hstep_b20p_den N D))%Q)
    by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
  assert (Hdennz : (~ rsi_QofZ (hstep_b20p_den N D) == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0 _ HdenQ); symmetry; exact Hz).
  assert (Hsc_pos : (0 < rsi_QofZ (2560000 * hstep_b20p_den N D)%Z)%Q)
    by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
  apply (proj1 (Qmult_le_r _ _ (rsi_QofZ (2560000 * hstep_b20p_den N D)%Z) Hsc_pos)).
  assert (EL : (2 * (rsi_QofZ (hstep_b20p_num N D) / rsi_QofZ (hstep_b20p_den N D))
                * rsi_QofZ (2560000 * hstep_b20p_den N D)%Z
                == rsi_QofZ (5120000 * hstep_b20p_num N D)%Z)%Q).
  { rewrite !hwin_QofZ_mul.
    change (rsi_QofZ 2560000%Z) with (2560000 # 1)%Q.
    change (rsi_QofZ 5120000%Z) with (5120000 # 1)%Q.
    field. exact Hdennz. }
  assert (ER : (rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B)
                * rsi_QofZ (2560000 * hstep_b20p_den N D)%Z
                == rsi_QofZ ((r + 1) * 3466 * hstep_b20p_den N D)%Z)%Q).
  { unfold hstep_c_strip, hstep_B.
    rewrite !hwin_QofZ_mul.
    change (rsi_QofZ 512%Z) with (512 # 1)%Q.
    change (rsi_QofZ 2560000%Z) with (2560000 # 1)%Q.
    change (rsi_QofZ 3466%Z) with (3466 # 1)%Q.
    field. }
  rewrite EL, ER.
  apply hwin_QofZ_le. exact Hchk.
Defined.

(* ---- combined per-strip checker & chunked 512-entry certificate ---- *)

Definition hstep_strip_check (r N D : Z) : bool :=
  andb (Z.ltb 0%Z D)
    (andb (Z.leb D N)
      (andb (Z.leb (2 * (N - D))%Z (N + D)%Z)
        (andb (hstep_pow512_check r N D)
              (hstep_b20p_check r N D)))).

Fixpoint hstep_check_all (idx : Z) (tbl : list (Z * Z)) : bool :=
  match tbl with
  | nil => true
  | (N, D) :: rest =>
      andb (hstep_strip_check idx N D) (hstep_check_all (idx + 1)%Z rest)
  end.

Lemma hstep_check_all_app : forall (l1 l2 : list (Z * Z)) (idx : Z),
  hstep_check_all idx (l1 ++ l2) =
  andb (hstep_check_all idx l1)
       (hstep_check_all (idx + Z.of_nat (length l1))%Z l2).
Proof.
  induction l1 as [| [N D] rest IH]; intros l2 idx.
  - cbn [app length hstep_check_all].
    change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r. reflexivity.
  - cbn [app length hstep_check_all].
    rewrite IH, Bool.andb_assoc.
    f_equal. f_equal.
    rewrite Nat2Z.inj_succ. lia.
Defined.

Lemma hstep_check_all_nth : forall (tbl : list (Z * Z)) (idx : Z) (k : nat) (N D : Z),
  hstep_check_all idx tbl = true ->
  nth_error tbl k = Some (N, D) ->
  hstep_strip_check (idx + Z.of_nat k)%Z N D = true.
Proof.
  induction tbl as [| [N0 D0] rest IH]; intros idx k N D Hchk Hnth.
  - destruct k; discriminate.
  - cbn [hstep_check_all] in Hchk.
    apply Bool.andb_true_iff in Hchk. destruct Hchk as [Hhd Htl].
    destruct k as [| k'].
    + cbn [nth_error] in Hnth. injection Hnth as HN HD. subst N0 D0.
      change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r. exact Hhd.
    + cbn [nth_error] in Hnth.
      pose proof (IH (idx + 1)%Z k' N D Htl Hnth) as Hres.
      replace (idx + Z.of_nat (S k'))%Z with ((idx + 1) + Z.of_nat k')%Z
        by (rewrite Nat2Z.inj_succ; lia).
      exact Hres.
Defined.

(* 512-entry Stern-Brocot optimal table split into 8 chunks of 64 entries *)

Definition hstep_strip_tbl_0 : list (Z * Z) :=
  (5174%Z, 5167%Z) :: (4068%Z, 4057%Z) :: (1727%Z, 1720%Z) :: (2407%Z, 2394%Z) ::
  (1334%Z, 1325%Z) :: (2843%Z, 2820%Z) :: (4559%Z, 4516%Z) :: (557%Z, 551%Z) ::
  (578%Z, 571%Z) :: (818%Z, 807%Z) :: (1150%Z, 1133%Z) :: (1117%Z, 1099%Z) ::
  (1261%Z, 1239%Z) :: (1225%Z, 1202%Z) :: (1542%Z, 1511%Z) :: (140%Z, 137%Z) ::
  (879%Z, 859%Z) :: (540%Z, 527%Z) :: (1457%Z, 1420%Z) :: (861%Z, 838%Z) ::
  (1213%Z, 1179%Z) :: (443%Z, 430%Z) :: (1109%Z, 1075%Z) :: (782%Z, 757%Z) ::
  (631%Z, 610%Z) :: (983%Z, 949%Z) :: (1198%Z, 1155%Z) :: (457%Z, 440%Z) ::
  (961%Z, 924%Z) :: (201%Z, 193%Z) :: (2141%Z, 2053%Z) :: (684%Z, 655%Z) ::
  (801%Z, 766%Z) :: (778%Z, 743%Z) :: (605%Z, 577%Z) :: (946%Z, 901%Z) ::
  (307%Z, 292%Z) :: (1037%Z, 985%Z) :: (1536%Z, 1457%Z) :: (626%Z, 593%Z) ::
  (463%Z, 438%Z) :: (199%Z, 188%Z) :: (389%Z, 367%Z) :: (415%Z, 391%Z) ::
  (626%Z, 589%Z) :: (265%Z, 249%Z) :: (957%Z, 898%Z) :: (747%Z, 700%Z) ::
  (779%Z, 729%Z) :: (275%Z, 257%Z) :: (1274%Z, 1189%Z) :: (559%Z, 521%Z) ::
  (751%Z, 699%Z) :: (539%Z, 501%Z) :: (432%Z, 401%Z) :: (767%Z, 711%Z) ::
  (579%Z, 536%Z) :: (384%Z, 355%Z) :: (508%Z, 469%Z) :: (910%Z, 839%Z) ::
  (164%Z, 151%Z) :: (621%Z, 571%Z) :: (1003%Z, 921%Z) :: (747%Z, 685%Z) ::
  nil.

Definition hstep_strip_tbl_1 : list (Z * Z) :=
  (368%Z, 337%Z) :: (737%Z, 674%Z) :: (542%Z, 495%Z) :: (523%Z, 477%Z) ::
  (527%Z, 480%Z) :: (553%Z, 503%Z) :: (491%Z, 446%Z) :: (323%Z, 293%Z) ::
  (797%Z, 722%Z) :: (514%Z, 465%Z) :: (145%Z, 131%Z) :: (225%Z, 203%Z) ::
  (697%Z, 628%Z) :: (459%Z, 413%Z) :: (769%Z, 691%Z) :: (302%Z, 271%Z) ::
  (414%Z, 371%Z) :: (276%Z, 247%Z) :: (668%Z, 597%Z) :: (307%Z, 274%Z) ::
  (1941%Z, 1730%Z) :: (555%Z, 494%Z) :: (9%Z, 8%Z) :: (276%Z, 245%Z) ::
  (185%Z, 164%Z) :: (401%Z, 355%Z) :: (509%Z, 450%Z) :: (871%Z, 769%Z) ::
  (448%Z, 395%Z) :: (159%Z, 140%Z) :: (58%Z, 51%Z) :: (320%Z, 281%Z) ::
  (1032%Z, 905%Z) :: (499%Z, 437%Z) :: (287%Z, 251%Z) :: (308%Z, 269%Z) ::
  (446%Z, 389%Z) :: (597%Z, 520%Z) :: (315%Z, 274%Z) :: (434%Z, 377%Z) ::
  (566%Z, 491%Z) :: (187%Z, 162%Z) :: (393%Z, 340%Z) :: (272%Z, 235%Z) ::
  (328%Z, 283%Z) :: (159%Z, 137%Z) :: (43%Z, 37%Z) :: (462%Z, 397%Z) ::
  (430%Z, 369%Z) :: (860%Z, 737%Z) :: (541%Z, 463%Z) :: (461%Z, 394%Z) ::
  (157%Z, 134%Z) :: (149%Z, 127%Z) :: (457%Z, 389%Z) :: (947%Z, 805%Z) ::
  (364%Z, 309%Z) :: (289%Z, 245%Z) :: (339%Z, 287%Z) :: (110%Z, 93%Z) ::
  (167%Z, 141%Z) :: (542%Z, 457%Z) :: (671%Z, 565%Z) :: (993%Z, 835%Z) ::
  nil.

Definition hstep_strip_tbl_2 : list (Z * Z) :=
  (493%Z, 414%Z) :: (347%Z, 291%Z) :: (603%Z, 505%Z) :: (941%Z, 787%Z) ::
  (443%Z, 370%Z) :: (440%Z, 367%Z) :: (443%Z, 369%Z) :: (333%Z, 277%Z) ::
  (254%Z, 211%Z) :: (311%Z, 258%Z) :: (513%Z, 425%Z) :: (139%Z, 115%Z) ::
  (328%Z, 271%Z) :: (486%Z, 401%Z) :: (517%Z, 426%Z) :: (446%Z, 367%Z) ::
  (331%Z, 272%Z) :: (184%Z, 151%Z) :: (471%Z, 386%Z) :: (369%Z, 302%Z) ::
  (531%Z, 434%Z) :: (185%Z, 151%Z) :: (384%Z, 313%Z) :: (414%Z, 337%Z) ::
  (155%Z, 126%Z) :: (271%Z, 220%Z) :: (280%Z, 227%Z) :: (520%Z, 421%Z) ::
  (47%Z, 38%Z) :: (431%Z, 348%Z) :: (253%Z, 204%Z) :: (267%Z, 215%Z) ::
  (337%Z, 271%Z) :: (457%Z, 367%Z) :: (101%Z, 81%Z) :: (226%Z, 181%Z) ::
  (999%Z, 799%Z) :: (313%Z, 250%Z) :: (425%Z, 339%Z) :: (349%Z, 278%Z) ::
  (621%Z, 494%Z) :: (394%Z, 313%Z) :: (150%Z, 119%Z) :: (491%Z, 389%Z) ::
  (431%Z, 341%Z) :: (81%Z, 64%Z) :: (493%Z, 389%Z) :: (283%Z, 223%Z) ::
  (474%Z, 373%Z) :: (495%Z, 389%Z) :: (460%Z, 361%Z) :: (430%Z, 337%Z) ::
  (681%Z, 533%Z) :: (87%Z, 68%Z) :: (360%Z, 281%Z) :: (517%Z, 403%Z) ::
  (167%Z, 130%Z) :: (283%Z, 220%Z) :: (541%Z, 420%Z) :: (89%Z, 69%Z) ::
  (660%Z, 511%Z) :: (97%Z, 75%Z) :: (768%Z, 593%Z) :: (616%Z, 475%Z) ::
  nil.

Definition hstep_strip_tbl_3 : list (Z * Z) :=
  (187%Z, 144%Z) :: (342%Z, 263%Z) :: (306%Z, 235%Z) :: (369%Z, 283%Z) ::
  (346%Z, 265%Z) :: (370%Z, 283%Z) :: (199%Z, 152%Z) :: (215%Z, 164%Z) ::
  (319%Z, 243%Z) :: (163%Z, 124%Z) :: (541%Z, 411%Z) :: (605%Z, 459%Z) ::
  (392%Z, 297%Z) :: (189%Z, 143%Z) :: (491%Z, 371%Z) :: (273%Z, 206%Z) ::
  (211%Z, 159%Z) :: (493%Z, 371%Z) :: (165%Z, 124%Z) :: (497%Z, 373%Z) ::
  (479%Z, 359%Z) :: (163%Z, 122%Z) :: (392%Z, 293%Z) :: (351%Z, 262%Z) ::
  (711%Z, 530%Z) :: (493%Z, 367%Z) :: (152%Z, 113%Z) :: (823%Z, 611%Z) ::
  (495%Z, 367%Z) :: (339%Z, 251%Z) :: (472%Z, 349%Z) :: (237%Z, 175%Z) ::
  (278%Z, 205%Z) :: (239%Z, 176%Z) :: (257%Z, 189%Z) :: (369%Z, 271%Z) ::
  (679%Z, 498%Z) :: (370%Z, 271%Z) :: (458%Z, 335%Z) :: (371%Z, 271%Z) ::
  (207%Z, 151%Z) :: (151%Z, 110%Z) :: (411%Z, 299%Z) :: (479%Z, 348%Z) ::
  (521%Z, 378%Z) :: (432%Z, 313%Z) :: (416%Z, 301%Z) :: (155%Z, 112%Z) ::
  (273%Z, 197%Z) :: (315%Z, 227%Z) :: (346%Z, 249%Z) :: (391%Z, 281%Z) ::
  (209%Z, 150%Z) :: (233%Z, 167%Z) :: (387%Z, 277%Z) :: (277%Z, 198%Z) ::
  (311%Z, 222%Z) :: (101%Z, 72%Z) :: (420%Z, 299%Z) :: (128%Z, 91%Z) ::
  (331%Z, 235%Z) :: (244%Z, 173%Z) :: (298%Z, 211%Z) :: (338%Z, 239%Z) ::
  nil.

Definition hstep_strip_tbl_4 : list (Z * Z) :=
  (228%Z, 161%Z) :: (251%Z, 177%Z) :: (71%Z, 50%Z) :: (428%Z, 301%Z) ::
  (215%Z, 151%Z) :: (365%Z, 256%Z) :: (237%Z, 166%Z) :: (193%Z, 135%Z) ::
  (136%Z, 95%Z) :: (248%Z, 173%Z) :: (478%Z, 333%Z) :: (746%Z, 519%Z) ::
  (344%Z, 239%Z) :: (356%Z, 247%Z) :: (267%Z, 185%Z) :: (211%Z, 146%Z) ::
  (178%Z, 123%Z) :: (242%Z, 167%Z) :: (267%Z, 184%Z) :: (263%Z, 181%Z) ::
  (275%Z, 189%Z) :: (271%Z, 186%Z) :: (391%Z, 268%Z) :: (187%Z, 128%Z) ::
  (414%Z, 283%Z) :: (167%Z, 114%Z) :: (421%Z, 287%Z) :: (354%Z, 241%Z) ::
  (303%Z, 206%Z) :: (190%Z, 129%Z) :: (264%Z, 179%Z) :: (319%Z, 216%Z) ::
  (454%Z, 307%Z) :: (271%Z, 183%Z) :: (433%Z, 292%Z) :: (49%Z, 33%Z) ::
  (397%Z, 267%Z) :: (67%Z, 45%Z) :: (82%Z, 55%Z) :: (421%Z, 282%Z) ::
  (148%Z, 99%Z) :: (247%Z, 165%Z) :: (739%Z, 493%Z) :: (710%Z, 473%Z) ::
  (245%Z, 163%Z) :: (295%Z, 196%Z) :: (211%Z, 140%Z) :: (246%Z, 163%Z) ::
  (269%Z, 178%Z) :: (171%Z, 113%Z) :: (247%Z, 163%Z) :: (349%Z, 230%Z) ::
  (313%Z, 206%Z) :: (283%Z, 186%Z) :: (291%Z, 191%Z) :: (119%Z, 78%Z) ::
  (414%Z, 271%Z) :: (257%Z, 168%Z) :: (337%Z, 220%Z) :: (181%Z, 118%Z) ::
  (192%Z, 125%Z) :: (283%Z, 184%Z) :: (211%Z, 137%Z) :: (219%Z, 142%Z) ::
  nil.

Definition hstep_strip_tbl_5 : list (Z * Z) :=
  (122%Z, 79%Z) :: (433%Z, 280%Z) :: (367%Z, 237%Z) :: (245%Z, 158%Z) ::
  (427%Z, 275%Z) :: (227%Z, 146%Z) :: (383%Z, 246%Z) :: (198%Z, 127%Z) ::
  (217%Z, 139%Z) :: (383%Z, 245%Z) :: (371%Z, 237%Z) :: (453%Z, 289%Z) ::
  (124%Z, 79%Z) :: (657%Z, 418%Z) :: (277%Z, 176%Z) :: (197%Z, 125%Z) ::
  (101%Z, 64%Z) :: (433%Z, 274%Z) :: (144%Z, 91%Z) :: (328%Z, 207%Z) ::
  (311%Z, 196%Z) :: (143%Z, 90%Z) :: (568%Z, 357%Z) :: (419%Z, 263%Z) ::
  (343%Z, 215%Z) :: (254%Z, 159%Z) :: (859%Z, 537%Z) :: (354%Z, 221%Z) ::
  (401%Z, 250%Z) :: (416%Z, 259%Z) :: (193%Z, 120%Z) :: (153%Z, 95%Z) ::
  (229%Z, 142%Z) :: (239%Z, 148%Z) :: (435%Z, 269%Z) :: (319%Z, 197%Z) ::
  (287%Z, 177%Z) :: (151%Z, 93%Z) :: (239%Z, 147%Z) :: (267%Z, 164%Z) ::
  (194%Z, 119%Z) :: (191%Z, 117%Z) :: (358%Z, 219%Z) :: (275%Z, 168%Z) ::
  (218%Z, 133%Z) :: (389%Z, 237%Z) :: (166%Z, 101%Z) :: (446%Z, 271%Z) ::
  (206%Z, 125%Z) :: (302%Z, 183%Z) :: (233%Z, 141%Z) :: (369%Z, 223%Z) ::
  (227%Z, 137%Z) :: (297%Z, 179%Z) :: (319%Z, 192%Z) :: (188%Z, 113%Z) ::
  (758%Z, 455%Z) :: (352%Z, 211%Z) :: (147%Z, 88%Z) :: (92%Z, 55%Z) ::
  (67%Z, 40%Z) :: (317%Z, 189%Z) :: (304%Z, 181%Z) :: (37%Z, 22%Z) ::
  nil.

Definition hstep_strip_tbl_6 : list (Z * Z) :=
  (645%Z, 383%Z) :: (285%Z, 169%Z) :: (179%Z, 106%Z) :: (394%Z, 233%Z) ::
  (276%Z, 163%Z) :: (529%Z, 312%Z) :: (236%Z, 139%Z) :: (981%Z, 577%Z) ::
  (349%Z, 205%Z) :: (179%Z, 105%Z) :: (169%Z, 99%Z) :: (200%Z, 117%Z) ::
  (190%Z, 111%Z) :: (785%Z, 458%Z) :: (242%Z, 141%Z) :: (452%Z, 263%Z) ::
  (475%Z, 276%Z) :: (355%Z, 206%Z) :: (195%Z, 113%Z) :: (216%Z, 125%Z) ::
  (154%Z, 89%Z) :: (175%Z, 101%Z) :: (203%Z, 117%Z) :: (172%Z, 99%Z) ::
  (127%Z, 73%Z) :: (331%Z, 190%Z) :: (157%Z, 90%Z) :: (138%Z, 79%Z) ::
  (509%Z, 291%Z) :: (282%Z, 161%Z) :: (335%Z, 191%Z) :: (209%Z, 119%Z) ::
  (707%Z, 402%Z) :: (199%Z, 113%Z) :: (164%Z, 93%Z) :: (279%Z, 158%Z) ::
  (267%Z, 151%Z) :: (193%Z, 109%Z) :: (250%Z, 141%Z) :: (332%Z, 187%Z) ::
  (2425%Z, 1364%Z) :: (162%Z, 91%Z) :: (41%Z, 23%Z) :: (191%Z, 107%Z) ::
  (143%Z, 80%Z) :: (213%Z, 119%Z) :: (233%Z, 130%Z) :: (341%Z, 190%Z) ::
  (257%Z, 143%Z) :: (853%Z, 474%Z) :: (173%Z, 96%Z) :: (240%Z, 133%Z) ::
  (365%Z, 202%Z) :: (503%Z, 278%Z) :: (337%Z, 186%Z) :: (127%Z, 70%Z) ::
  (347%Z, 191%Z) :: (322%Z, 177%Z) :: (235%Z, 129%Z) :: (166%Z, 91%Z) ::
  (316%Z, 173%Z) :: (214%Z, 117%Z) :: (174%Z, 95%Z) :: (409%Z, 223%Z) ::
  nil.

Definition hstep_strip_tbl_7 : list (Z * Z) :=
  (191%Z, 104%Z) :: (217%Z, 118%Z) :: (337%Z, 183%Z) :: (201%Z, 109%Z) ::
  (373%Z, 202%Z) :: (453%Z, 245%Z) :: (187%Z, 101%Z) :: (254%Z, 137%Z) ::
  (414%Z, 223%Z) :: (277%Z, 149%Z) :: (121%Z, 65%Z) :: (192%Z, 103%Z) ::
  (1329%Z, 712%Z) :: (200%Z, 107%Z) :: (350%Z, 187%Z) :: (283%Z, 151%Z) ::
  (137%Z, 73%Z) :: (109%Z, 58%Z) :: (207%Z, 110%Z) :: (277%Z, 147%Z) ::
  (217%Z, 115%Z) :: (325%Z, 172%Z) :: (263%Z, 139%Z) :: (629%Z, 332%Z) ::
  (203%Z, 107%Z) :: (663%Z, 349%Z) :: (331%Z, 174%Z) :: (501%Z, 263%Z) ::
  (330%Z, 173%Z) :: (170%Z, 89%Z) :: (197%Z, 103%Z) :: (113%Z, 59%Z) ::
  (140%Z, 73%Z) :: (169%Z, 88%Z) :: (25%Z, 13%Z) :: (233%Z, 121%Z) ::
  (403%Z, 209%Z) :: (363%Z, 188%Z) :: (640%Z, 331%Z) :: (424%Z, 219%Z) ::
  (95%Z, 49%Z) :: (497%Z, 256%Z) :: (243%Z, 125%Z) :: (146%Z, 75%Z) ::
  (269%Z, 138%Z) :: (203%Z, 104%Z) :: (43%Z, 22%Z) :: (366%Z, 187%Z) ::
  (390%Z, 199%Z) :: (157%Z, 80%Z) :: (169%Z, 86%Z) :: (490%Z, 249%Z) ::
  (400%Z, 203%Z) :: (294%Z, 149%Z) :: (245%Z, 124%Z) :: (184%Z, 93%Z) ::
  (422%Z, 213%Z) :: (123%Z, 62%Z) :: (296%Z, 149%Z) :: (185%Z, 93%Z) ::
  (247%Z, 124%Z) :: (369%Z, 185%Z) :: (739%Z, 370%Z) :: (2%Z, 1%Z) ::
  nil.

Lemma hstep_strip_tbl_len_0 : length hstep_strip_tbl_0 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_1 : length hstep_strip_tbl_1 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_2 : length hstep_strip_tbl_2 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_3 : length hstep_strip_tbl_3 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_4 : length hstep_strip_tbl_4 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_5 : length hstep_strip_tbl_5 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_6 : length hstep_strip_tbl_6 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_7 : length hstep_strip_tbl_7 = 64%nat. Proof. reflexivity. Defined.

Lemma hstep_strips_chunk_0 : hstep_check_all 0%Z hstep_strip_tbl_0 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_1 : hstep_check_all 64%Z hstep_strip_tbl_1 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_2 : hstep_check_all 128%Z hstep_strip_tbl_2 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_3 : hstep_check_all 192%Z hstep_strip_tbl_3 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_4 : hstep_check_all 256%Z hstep_strip_tbl_4 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_5 : hstep_check_all 320%Z hstep_strip_tbl_5 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_6 : hstep_check_all 384%Z hstep_strip_tbl_6 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_7 : hstep_check_all 448%Z hstep_strip_tbl_7 = true.
Proof. vm_compute. reflexivity. Defined.

Definition hstep_strip_table : list (Z * Z) :=
  hstep_strip_tbl_0 ++ hstep_strip_tbl_1 ++ hstep_strip_tbl_2 ++ hstep_strip_tbl_3
  ++ hstep_strip_tbl_4 ++ hstep_strip_tbl_5 ++ hstep_strip_tbl_6 ++ hstep_strip_tbl_7.

Lemma hstep_strip_table_len : length hstep_strip_table = 512%nat.
Proof.
  unfold hstep_strip_table.
  rewrite !length_app.
  rewrite hstep_strip_tbl_len_0, hstep_strip_tbl_len_1,
          hstep_strip_tbl_len_2, hstep_strip_tbl_len_3,
          hstep_strip_tbl_len_4, hstep_strip_tbl_len_5,
          hstep_strip_tbl_len_6, hstep_strip_tbl_len_7.
  reflexivity.
Defined.

Lemma hstep_strips_ok_bool : hstep_check_all 0%Z hstep_strip_table = true.
Proof.
  unfold hstep_strip_table.
  rewrite !hstep_check_all_app.
  rewrite hstep_strip_tbl_len_0, hstep_strip_tbl_len_1,
          hstep_strip_tbl_len_2, hstep_strip_tbl_len_3,
          hstep_strip_tbl_len_4, hstep_strip_tbl_len_5,
          hstep_strip_tbl_len_6.
  change (0 + Z.of_nat 64)%Z with 64%Z.
  change (64 + Z.of_nat 64)%Z with 128%Z.
  change (128 + Z.of_nat 64)%Z with 192%Z.
  change (192 + Z.of_nat 64)%Z with 256%Z.
  change (256 + Z.of_nat 64)%Z with 320%Z.
  change (320 + Z.of_nat 64)%Z with 384%Z.
  change (384 + Z.of_nat 64)%Z with 448%Z.
  rewrite hstep_strips_chunk_0, hstep_strips_chunk_1,
          hstep_strips_chunk_2, hstep_strips_chunk_3,
          hstep_strips_chunk_4, hstep_strips_chunk_5,
          hstep_strips_chunk_6, hstep_strips_chunk_7.
  reflexivity.
Defined.

Theorem hstep_strips_ok : zzBoolT (hstep_check_all 0%Z hstep_strip_table).
Proof.
  unfold zzBoolT. rewrite hstep_strips_ok_bool. exact tt.
Defined.

(* ==================== Section 3: strip application & full-range per-prime pin ==================== *)

Lemma hstep_Z_mul3_perm : forall a b c : Z, (a * (b * c) = b * (c * a))%Z.
Proof. intros a b c. ring. Defined.

Lemma hstep_strip_t_le_half : forall N D : Z,
  (0 < D)%Z -> (D <= N)%Z -> (2 * (N - D) <= N + D)%Z ->
  (hwin_strip_t N D <= Qmake 1 2)%Q.
Proof.
  intros N D HD HDN Hle.
  unfold hwin_strip_t, Qdiv.
  assert (Hdp : (0 < rsi_QofZ (N + D)%Z)%Q)
    by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
  assert (Hdnz : (~ rsi_QofZ (N + D)%Z == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0 _ Hdp); symmetry; exact Hz).
  assert (H2p : (0 < rsi_QofZ (N + D)%Z * (2 # 1))%Q)
    by (apply hwin_Qmult_pos; [exact Hdp | unfold Qlt; cbn; lia]).
  apply (proj1 (Qmult_le_r _ _ (rsi_QofZ (N + D)%Z * (2 # 1))%Q H2p)).
  assert (EL : ((rsi_QofZ (N - D)%Z * / rsi_QofZ (N + D)%Z) * (rsi_QofZ (N + D)%Z * (2 # 1))
                == rsi_QofZ (2 * (N - D))%Z)%Q).
  { rewrite hwin_QofZ_mul. change (rsi_QofZ 2%Z) with (2 # 1)%Q. field. exact Hdnz. }
  assert (ER : ((Qmake 1 2) * (rsi_QofZ (N + D)%Z * (2 # 1)) == rsi_QofZ (N + D)%Z)%Q)
    by field.
  rewrite EL, ER.
  apply hwin_QofZ_le. exact Hle.
Defined.

Lemma hstep_strip_apply : forall p r N D : Z,
  (2 <= p)%Z ->
  Z.log2 (Z.pow p hstep_B) = (hstep_B * Z.log2 p + r)%Z ->
  (0 <= r < hstep_B)%Z ->
  hstep_strip_check r N D = true ->
  (rsi_prime_lnub p
   <= rsi_QofZ (Z.log2 (Z.pow p hstep_B) + 1)%Z
      * (hstep_c_strip / rsi_QofZ hstep_B))%Q.
Proof.
  intros p r N D Hp2 Hreq [Hr0 HrB] Hchk.
  unfold hstep_strip_check in Hchk.
  apply Bool.andb_true_iff in Hchk. destruct Hchk as [HD_b Hchk1].
  apply Bool.andb_true_iff in Hchk1. destruct Hchk1 as [HDN_b Hchk2].
  apply Bool.andb_true_iff in Hchk2. destruct Hchk2 as [Ht12_b Hchk3].
  apply Bool.andb_true_iff in Hchk3. destruct Hchk3 as [Hpow_b Hb20_b].
  apply Z.ltb_lt in HD_b.
  apply Z.leb_le in HDN_b.
  apply Z.leb_le in Ht12_b.
  pose proof (hstep_pow512_check_sound r N D Hr0 ltac:(lia) ltac:(lia) Hpow_b) as Hpow.
  pose proof (hstep_b20p_check_sound r N D HD_b HDN_b Hb20_b) as HB20.
  pose proof (hstep_strip_t_le_half N D HD_b HDN_b Ht12_b) as Ht12.
  set (l := Z.log2 p) in *.
  assert (Hp0 : (0 < p)%Z) by lia.
  assert (Hl0 : (0 <= l)%Z) by (unfold l; apply Z.log2_nonneg).
  assert (H2l_pos : (0 < Z.pow 2 l)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (HpB_pos : (0 < Z.pow p hstep_B)%Z)
    by (apply Z.pow_pos_nonneg; [exact Hp0 | unfold hstep_B; lia]).
  destruct (Z.log2_spec (Z.pow p hstep_B) HpB_pos) as [_ HpB_hi].
  assert (Hpow_split :
    (Z.pow 2 (Z.succ (Z.log2 (Z.pow p hstep_B)))
     = Z.pow (Z.pow 2 l) hstep_B * Z.pow 2 (r + 1))%Z).
  { rewrite Hreq.
    replace (Z.succ (hstep_B * l + r))%Z with (hstep_B * l + (r + 1))%Z by lia.
    rewrite (Z.pow_add_r 2 (hstep_B * l)%Z (r + 1)%Z) by (unfold hstep_B in *; lia).
    rewrite (Z.mul_comm hstep_B l), Z.pow_mul_r by (unfold hstep_B in *; lia).
    reflexivity. }
  rewrite Hpow_split in HpB_hi.
  assert (HDB_pos : (0 < Z.pow D hstep_B)%Z)
    by (apply Z.pow_pos_nonneg; [exact HD_b | unfold hstep_B; lia]).
  assert (H2lB_nn : (0 <= Z.pow (Z.pow 2 l) hstep_B)%Z)
    by (apply Z.pow_nonneg; lia).
  assert (Hpow_lt : (Z.pow (D * p)%Z hstep_B < Z.pow (N * Z.pow 2 l)%Z hstep_B)%Z).
  { rewrite Z.pow_mul_l, Z.pow_mul_l.
    assert (H1 : (Z.pow D hstep_B * Z.pow p hstep_B
                  < Z.pow D hstep_B * (Z.pow (Z.pow 2 l) hstep_B * Z.pow 2 (r + 1)))%Z).
    { apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ HDB_pos)). exact HpB_hi. }
    rewrite hstep_Z_mul3_perm in H1.
    assert (H2 : (Z.pow (Z.pow 2 l) hstep_B * (Z.pow 2 (r + 1) * Z.pow D hstep_B)
                  <= Z.pow (Z.pow 2 l) hstep_B * Z.pow N hstep_B)%Z).
    { apply (Z.mul_le_mono_nonneg_l _ _ _ H2lB_nn). exact Hpow. }
    rewrite (Z.mul_comm (Z.pow (Z.pow 2 l) hstep_B) (Z.pow N hstep_B)) in H2.
    exact (Z.lt_le_trans _ _ _ H1 H2). }
  assert (HDp_le : (D * p <= N * Z.pow 2 l)%Z).
  { destruct (Z_le_gt_dec (D * p)%Z (N * Z.pow 2 l)%Z) as [Hle | Hgt].
    - exact Hle.
    - exfalso.
      assert (Ha0 : (0 <= N * Z.pow 2 l)%Z) by (apply Z.mul_nonneg_nonneg; lia).
      pose proof (Z.pow_lt_mono_l (N * Z.pow 2 l)%Z (D * p)%Z hstep_B
                    ltac:(unfold hstep_B; lia) ltac:(lia)) as Hcontra.
      exact (Z.lt_asymm _ _ Hpow_lt Hcontra). }
  assert (Htq_le : (rsi_tq_p p <= hwin_strip_t N D)%Q).
  { unfold rsi_tq_p, hwin_strip_t, Qdiv. fold l.
    assert (Hbp : (0 < rsi_QofZ (p + Z.pow 2 l)%Z)%Q)
      by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
    assert (Hdp : (0 < rsi_QofZ (N + D)%Z)%Q)
      by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
    assert (Hbnz : (~ rsi_QofZ (p + Z.pow 2 l)%Z == 0)%Q)
      by (intro Hz; apply (Qlt_not_eq 0 _ Hbp); symmetry; exact Hz).
    assert (Hdnz : (~ rsi_QofZ (N + D)%Z == 0)%Q)
      by (intro Hz; apply (Qlt_not_eq 0 _ Hdp); symmetry; exact Hz).
    assert (Hbdp : (0 < rsi_QofZ (p + Z.pow 2 l)%Z * rsi_QofZ (N + D)%Z)%Q)
      by (apply hwin_Qmult_pos; assumption).
    apply (proj1 (Qmult_le_r _ _ (rsi_QofZ (p + Z.pow 2 l)%Z * rsi_QofZ (N + D)%Z)%Q Hbdp)).
    assert (EL : ((rsi_QofZ (p - Z.pow 2 l)%Z * / rsi_QofZ (p + Z.pow 2 l)%Z)
                  * (rsi_QofZ (p + Z.pow 2 l)%Z * rsi_QofZ (N + D)%Z)
                  == rsi_QofZ ((p - Z.pow 2 l) * (N + D))%Z)%Q).
    { rewrite hwin_QofZ_mul. field. exact Hbnz. }
    assert (ER : ((rsi_QofZ (N - D)%Z * / rsi_QofZ (N + D)%Z)
                  * (rsi_QofZ (p + Z.pow 2 l)%Z * rsi_QofZ (N + D)%Z)
                  == rsi_QofZ ((N - D) * (p + Z.pow 2 l))%Z)%Q).
    { rewrite hwin_QofZ_mul. field. exact Hdnz. }
    rewrite EL, ER.
    apply hwin_QofZ_le.
    assert (Hdiff : ((N - D) * (p + Z.pow 2 l) - (p - Z.pow 2 l) * (N + D)
                     = 2 * (N * Z.pow 2 l - D * p))%Z) by ring.
    clear - HDp_le Hdiff. lia. }
  assert (Hcar : (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p)
                  <= hwin_B20p (rsi_tq_p p))%Q).
  { apply rsi_qleT_imp_le.
    apply (hwin_carrier_le p).
    unfold zzZLeT. rewrite (proj2 (Z.leb_le 1%Z p) ltac:(lia)). exact tt. }
  assert (Hmono : (hwin_B20p (rsi_tq_p p) <= hwin_B20p (hwin_strip_t N D))%Q).
  { apply rsi_qleT_imp_le.
    apply (hwin_B20p_mono (rsi_tq_p p) (hwin_strip_t N D)).
    - apply rsi_le_imp_qleT. apply rsi_tq_p_ge0. exact Hp0.
    - apply rsi_le_imp_qleT. exact Htq_le.
    - apply rsi_le_imp_qleT. exact Ht12. }
  assert (Hatanh : (2 * (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))
                    <= rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
  { assert (Hle_b : (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p)
                     <= hwin_B20p (hwin_strip_t N D))%Q)
      by exact (Qle_trans _ _ _ Hcar Hmono).
    assert (Hnonneg : (0 <= rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))%Q).
    { pose proof (rsi_atanhQ_sum_pos 20 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp0)) as Hs0.
      pose proof (rsi_atanhQ_tail_pos 20 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp0) (rsi_tq_p_lt1 p Hp0)) as Ht0.
      apply (Qle_trans 0%Q (0 + 0)%Q _ ltac:(unfold Qplus, Qle; cbn; lia)
               (rsi_Qplus_le_compat _ _ _ _ Hs0 Ht0)). }
    assert (H2b : (2 * (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))
                   <= 2 * hwin_B20p (hwin_strip_t N D))%Q).
    { apply (Qmult_le_compat_nonneg 2%Q 2%Q _ _).
      - split; [unfold Qle; cbn; lia | apply Qle_refl].
      - split; [exact Hnonneg | exact Hle_b]. }
    exact (Qle_trans _ _ _ H2b HB20). }
  assert (Hln2 : (rsi_QofZ l * rsi_ln2_hi
                  <= rsi_QofZ (hstep_B * l)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
  { pose proof (rsi_qleT_imp_le _ _ rsi_ln2_ub_pin) as Hpin.
    assert (H693 : (Qmake 693148 1000000 <= hstep_c_strip)%Q)
      by (unfold hstep_c_strip, Qle; cbn; lia).
    assert (HBc : (hstep_c_strip == rsi_QofZ hstep_B * (hstep_c_strip / rsi_QofZ hstep_B))%Q)
      by (unfold hstep_c_strip, hstep_B, rsi_QofZ, Qdiv, Qinv, Qmult, Qeq; cbn; lia).
    assert (Hmul : (rsi_QofZ l * rsi_ln2_hi
                    <= rsi_QofZ l * (rsi_QofZ hstep_B * (hstep_c_strip / rsi_QofZ hstep_B)))%Q).
    { apply (Qmult_le_compat_nonneg (rsi_QofZ l) (rsi_QofZ l)
               rsi_ln2_hi (rsi_QofZ hstep_B * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
      - split; [apply rsi_QofZ_pos; exact Hl0 | apply Qle_refl].
      - split.
        + pose proof (rsi_qleT_imp_le _ _ rsi_merc_pos) as Hm0.
          pose proof (rsi_qleT_imp_le _ _ rsi_ln2_pair_valid) as Hpv.
          unfold rsi_ln2_lo in Hpv.
          exact (Qle_trans 0%Q (rsi_merc_half 40) rsi_ln2_hi Hm0 Hpv).
        + exact (Qle_trans rsi_ln2_hi (Qmake 693148 1000000) _
                   Hpin (Qle_trans _ hstep_c_strip _ H693 (rsi_qeq_imp_le _ _ HBc))). }
    assert (Hassoc : (rsi_QofZ l * (rsi_QofZ hstep_B * (hstep_c_strip / rsi_QofZ hstep_B))
                      == rsi_QofZ (hstep_B * l)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
    { rewrite hwin_QofZ_mul. ring. }
    exact (Qle_trans _ _ _ Hmul (rsi_qeq_imp_le _ _ Hassoc)). }
  unfold rsi_prime_lnub.
  apply rsi_Qred_le.
  fold l.
  assert (Hunits : (rsi_QofZ (hstep_B * l)%Z * (hstep_c_strip / rsi_QofZ hstep_B)
                    + rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B)
                    == rsi_QofZ (Z.log2 (Z.pow p hstep_B) + 1)%Z
                       * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
  { rewrite Hreq.
    replace (hstep_B * l + r + 1)%Z with (hstep_B * l + (r + 1))%Z by lia.
    rewrite (rsi_QofZ_add_eq (hstep_B * l)%Z (r + 1)%Z). ring. }
  exact (Qle_trans _
           (rsi_QofZ (hstep_B * l)%Z * (hstep_c_strip / rsi_QofZ hstep_B)
            + rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q _
           (rsi_Qplus_le_compat _ _ _ _ Hln2 Hatanh)
           (rsi_qeq_imp_le _ _ Hunits)).
Defined.

Theorem hstep_prime_lnub_B : forall p : Z,
  (2 <= p)%Z ->
  (rsi_prime_lnub p
   <= rsi_QofZ (Z.log2 (Z.pow p hstep_B) + 1)%Z
      * (hstep_c_strip / rsi_QofZ hstep_B))%Q.
Proof.
  intros p Hp2.
  set (l := Z.log2 p).
  set (r := (Z.log2 (Z.pow p hstep_B) - hstep_B * l)%Z).
  assert (Hp0 : (0 < p)%Z) by lia.
  assert (Hl0 : (0 <= l)%Z) by (unfold l; apply Z.log2_nonneg).
  assert (HpB_pos : (0 < Z.pow p hstep_B)%Z)
    by (apply Z.pow_pos_nonneg; [exact Hp0 | unfold hstep_B; lia]).
  destruct (Z.log2_spec p Hp0) as [Hp_lo Hp_hi].
  fold l in Hp_lo, Hp_hi.
  destruct (Z.log2_spec (Z.pow p hstep_B) HpB_pos) as [HpB_lo HpB_hi].
  assert (Hr0 : (0 <= r)%Z).
  { unfold r.
    destruct (Z_le_gt_dec (hstep_B * l)%Z (Z.log2 (Z.pow p hstep_B))) as [Hle | Hgt].
    - lia.
    - exfalso.
      assert (Hpow_lo : (Z.pow 2 (hstep_B * l) <= Z.pow p hstep_B)%Z).
      { rewrite (Z.mul_comm hstep_B l), Z.pow_mul_r by (unfold hstep_B; lia).
        apply Z.pow_le_mono_l. split; [apply Z.pow_nonneg; lia | exact Hp_lo]. }
      assert (Hsucc : (Z.succ (Z.log2 (Z.pow p hstep_B)) <= hstep_B * l)%Z) by lia.
      pose proof (Z.pow_le_mono_r 2%Z _ _ ltac:(lia) Hsucc) as Hstep.
      exact (Z.lt_irrefl (Z.pow p hstep_B)
               (Z.lt_le_trans _ _ _ HpB_hi (Z.le_trans _ _ _ Hstep Hpow_lo))). }
  assert (HrB : (r < hstep_B)%Z).
  { unfold r.
    destruct (Z_lt_ge_dec (Z.log2 (Z.pow p hstep_B)) (hstep_B * (l + 1))%Z) as [Hlt | Hge].
    - unfold hstep_B in *. lia.
    - exfalso.
      assert (Hpow_hi : (Z.pow p hstep_B < Z.pow 2 (hstep_B * (l + 1)))%Z).
      { rewrite (Z.mul_comm hstep_B (l + 1)%Z), Z.pow_mul_r by (unfold hstep_B; lia).
        apply Z.pow_lt_mono_l; [unfold hstep_B; lia |].
        split; [lia |].
        replace (l + 1)%Z with (Z.succ l)%Z by lia. exact Hp_hi. }
      assert (Hge' : (hstep_B * (l + 1) <= Z.log2 (Z.pow p hstep_B))%Z) by lia.
      pose proof (Z.pow_le_mono_r 2%Z _ _ ltac:(lia) Hge') as Hstep.
      exact (Z.lt_irrefl (Z.pow p hstep_B)
               (Z.lt_le_trans _ _ _ Hpow_hi (Z.le_trans _ _ _ Hstep HpB_lo))). }
  set (k := Z.to_nat r).
  assert (Hk_lt : (k < length hstep_strip_table)%nat).
  { rewrite hstep_strip_table_len.
    apply (proj2 (Nat2Z.inj_lt k 512%nat)).
    unfold k. rewrite Z2Nat.id by exact Hr0.
    change (Z.of_nat 512) with hstep_B. exact HrB. }
  destruct (nth_error hstep_strip_table k) as [[N D] |] eqn:Enth.
  - pose proof (hstep_check_all_nth hstep_strip_table 0%Z k N D
                  hstep_strips_ok_bool Enth) as Hchk.
    rewrite Z.add_0_l in Hchk.
    unfold k in Hchk. rewrite Z2Nat.id in Hchk by exact Hr0.
    apply (hstep_strip_apply p r N D Hp2); [| split; assumption | exact Hchk].
    unfold r, l. lia.
  - exfalso.
    exact (proj2 (nth_error_Some hstep_strip_table k) Hk_lt Enth).
Defined.

(* ==================== Section 4: assumption audit ==================== *)

Print Assumptions hstep_is_primeZ_to_nat.
Print Assumptions hstep_baseZ_spec_pow.
Print Assumptions hstep_baseZ_to_Lambda.
Print Assumptions hstep_strips_ok.
Print Assumptions hstep_strip_apply.
Print Assumptions hstep_prime_lnub_B.
