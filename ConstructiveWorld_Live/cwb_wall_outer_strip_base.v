(* ===================================================================== *)
(* File        : cwb_wall_outer_strip_base.v                             *)
(* Mission     : WP-A2-2 shared mechanism base for the B=1024 outer      *)
(*   window, REWRITTEN under the 20261203 re-route adjudication.  The    *)
(*   previous on-disk drafts died in the symbolic giant-power algebra    *)
(*   zone: coqc -time advanced into the Z.pow (variable base) 1024       *)
(*   region and then the process died without producing a .vo (the gate  *)
(*   freeze point sat exactly on solver calls and deep rewrites driven   *)
(*   on the 1024-exponent atoms).  This leaf is the ordered replacement  *)
(*   shape: LIGHT MECHANISM + ABSTRACT ROW PREDICATE + TABLE GLUE, in    *)
(*   the structural style of the green template cwb_wall_hstep_strip.v.  *)
(*   Section 1 keeps the small constant face verbatim: outer_B,          *)
(*   outer_c_lo, outer_c_mid, outer_D, outer_bonus, outer_capB,          *)
(*   outer_ppow_cap (G3-1), outer_c_mid_le_ln2_hi (G3-2),                *)
(*   outer_c_lo_le_c_mid, outer_bonus_eq, outer_Z_of_nat_1024.           *)
(*   Section 2 keeps the small Q face: the QofZ helpers,                 *)
(*   outer_qpow_nat_mono, the atanh monotonicity kit                     *)
(*   rsi_atanhQ_sum_mono_t / _step_le / _mono_K, outer_atanhQ_sum5_eq.   *)
(*   Section 3 keeps G3-4 outer_strip_ratio_t as the only face whose     *)
(*   statement mentions a giant power; its proof is an explicit chain of *)
(*   Z.log2_spec / Z.pow_le_mono_l / Z.pow_lt_mono_l / Z.pow_mul_l /     *)
(*   Z.pow_mul_r / Z.pow_add_r steps over atomic monomials with zero     *)
(*   solver calls on any goal carrying a 1024-exponent atom (the final   *)
(*   small-Z step runs lia only after clear - removed every giant        *)
(*   hypothesis).                                                        *)
(*   Section 4 is the abstract row predicate: the row triple Record      *)
(*   outer_row (r, N_r, t), the exact-form Prop predicate                *)
(*   outer_strip_row_ok (giant-power integer check AND the log lower     *)
(*   bound on 1024 * 2 * rsi_atanhQ_sum 5 t), the row-passing bundle     *)
(*   outer_row_pass (predicate AND D <= N_r AND the Qeq pinning t to the *)
(*   split quotient), the boolean row checker outer_row_check whose four *)
(*   conjuncts are exactly the four bundle facts, and the generic table  *)
(*   mechanism outer_check_all / _app / _nth.  All giant-power KERNEL    *)
(*   verdicts (Z.leb on N_r^1024 rows etc.) belong to the q-shard data   *)
(*   leaves and are run there by vm_compute; this leaf never evaluates   *)
(*   a single row.                                                       *)
(*   Section 5 is the table glue outer_strip_lb_pin_of_table: from the   *)
(*   row-passing hypothesis over bands [0, 1024) it proves, for every    *)
(*   p >= 2, log2(p^1024) * c_lo <= 1024 * rsi_prime_lnub p.  The proof  *)
(*   uses only Z.log2_spec, Z.log2_le_pow2 / Z.log2_lt_pow2 transfers,   *)
(*   Z.pow_le_mono_l / Z.pow_lt_mono_l, Z.pow_mul_r / Z.pow_add_r, the   *)
(*   atanh monotonicity kit, and the unified surplus 1024 * (c_mid -     *)
(*   c_lo) fed by l = log2 p >= 1.  Giant powers stay atomic: the row    *)
(*   bundle is consumed through its opaque outer_strip_row_ok head, and  *)
(*   the closing combination is an explicit Qle_trans chain - no lra,    *)
(*   no lia, no ring ever sees a 1024-exponent atom in this file.        *)
(* Type-exactness note: Q_scope carries no Z -> Q coercion, so the       *)
(*   schematic factors "r * outer_c_lo" and "Z.log2 (Z.pow p 1024) *     *)
(*   outer_c_lo" are written in their well-typed exact Qle forms         *)
(*   rsi_QofZ r * outer_c_lo and rsi_QofZ (Z.log2 (Z.pow p 1024%Z)) *    *)
(*   outer_c_lo.                                                         *)
(* Dependencies: Stdlib (Bool, List, PeanoNat, NArith, ZArith,           *)
(*   QArith.QArith, Lia, Lqa); cwb_rs_induct (work).  No legacy bridge   *)
(*   module is imported.  Pure constructive proofs; the only kernel      *)
(*   computations are single-point constant pins (outer_c_mid_le_ln2_hi,*)
(*   outer_c_lo_le_c_mid, outer_bonus_eq, outer_Z_of_nat_1024).          *)
(* ===================================================================== *)

From Stdlib Require Import Bool List PeanoNat Lia Lqa.
From Stdlib Require Import NArith ZArith QArith.QArith.

Require Import cwb_rs_induct.

(* ==================== Section 1. Constants, G3-1 and G3-2 ==================== *)

Definition outer_B : N := 1024%N.
Definition outer_c_lo : Q := (6931 # 10000)%Q.
Definition outer_c_mid : Q := (693147 # 1000000)%Q.
Definition outer_D : Z := 32768%Z.
Definition outer_bonus : Q := (752 # 15625)%Q.

Lemma outer_D_pos : (0 < outer_D)%Z.
Proof. unfold outer_D; lia. Qed.

Definition outer_capB (B : N) (p : Z) : Z := (Z.log2 (Z.pow p (Z.of_N B)) + 1)%Z.

(* G3-1: Pure integer power-of-two majorant for p^B. *)
Lemma outer_ppow_cap : forall (B : N) (p : Z),
  (1 <= B)%N -> (2 <= p)%Z ->
  (Z.pow p (Z.of_N B) <= Z.pow 2%Z (outer_capB B p))%Z.
Proof.
  intros B p HB Hp; unfold outer_capB.
  assert (HBZ : (1 <= Z.of_N B)%Z)
    by (pose proof (proj1 (N2Z.inj_le 1%N B) HB) as Hle;
        change (Z.of_N 1%N) with 1%Z in Hle; exact Hle).
  assert (HpB_pos : (0 < Z.pow p (Z.of_N B))%Z) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.log2_spec (Z.pow p (Z.of_N B)) HpB_pos) as [_ Hhi];
    rewrite Z.add_1_r; lia.
Qed.

(* G3-2: Small-denominator midpoint anchor below rsi_ln2_hi. *)
Lemma outer_c_mid_le_ln2_hi : (outer_c_mid <= rsi_ln2_hi)%Q.
Proof. apply (proj1 (Qle_bool_iff outer_c_mid rsi_ln2_hi)); vm_compute; reflexivity. Qed.

Lemma outer_c_lo_le_c_mid : (outer_c_lo <= outer_c_mid)%Q.
Proof. apply (proj1 (Qle_bool_iff outer_c_lo outer_c_mid)); vm_compute; reflexivity. Qed.

Lemma outer_bonus_eq : (1024 * (outer_c_mid - outer_c_lo) == outer_bonus)%Q.
Proof. unfold outer_c_mid, outer_c_lo, outer_bonus, Qeq; vm_compute; reflexivity. Qed.

Lemma outer_Z_of_nat_1024 : Z.of_N 1024%N = 1024%Z.
Proof. vm_compute; reflexivity. Qed.

(* ==================== Section 2. Q helpers and the atanh kit ==================== *)

Lemma outer_QofZ_mul : forall a b : Z,
  (rsi_QofZ (a * b)%Z == rsi_QofZ a * rsi_QofZ b)%Q.
Proof. intros a b; unfold rsi_QofZ, Qmult, Qeq; cbn [Qnum Qden]; lia. Qed.

Lemma outer_QofZ_le : forall a b : Z, (a <= b)%Z -> (rsi_QofZ a <= rsi_QofZ b)%Q.
Proof. intros a b Hab; unfold rsi_QofZ, Qle; cbn [Qnum Qden]; lia. Qed.

(* Generic positivity of a shifted rational image.  Proved once in a
   pow-free context so every call site is a pure term application with
   zero solver exposure. *)
Lemma outer_QofZ_add_pos : forall a b : Z, (0 < a)%Z -> (0 <= b)%Z ->
  (0 < rsi_QofZ (a + b)%Z)%Q.
Proof.
  intros a b Ha Hb.
  rewrite (rsi_QofZ_add_eq a b).
  apply (Qlt_le_trans 0%Q (rsi_QofZ a)%Q (rsi_QofZ a + rsi_QofZ b)%Q).
  - unfold rsi_QofZ, Qlt. cbn [Qnum Qden]. lia.
  - apply rsi_Qle_plus_r.
    unfold rsi_QofZ, Qle. cbn [Qnum Qden]. lia.
Qed.

Lemma outer_Qmult_pos : forall x y : Q, (0 < x)%Q -> (0 < y)%Q -> (0 < x * y)%Q.
Proof.
  intros x y Hx Hy; unfold Qlt, Qmult in *.
  destruct x as [xn xd]; destruct y as [yn yd]; cbn [Qnum Qden] in *.
  assert (Hxn : (0 < xn)%Z) by lia.
  assert (Hyn : (0 < yn)%Z) by lia.
  pose proof (Z.mul_pos_pos xn yn Hxn Hyn) as Hxy; lia.
Qed.

(* Generic ring facts for the Section 5 closing chain, proved once in
   this tiny atom-free context so the glue itself contains zero ring
   calls (each kernel ring normalization is replaced by a term
   application). *)
Lemma outer_Qmult_distr_r : forall x y z : Q,
  ((x + y) * z == x * z + y * z)%Q.
Proof. intros x y z. ring. Qed.

Lemma outer_Qscale_mix_distr : forall c a b k s : Q,
  (c * (a * b + k * s) == c * a * b + c * k * s)%Q.
Proof. intros c a b k s. ring. Qed.

Lemma outer_qpow_nat_mono : forall (k : nat) (s t : Q),
  (0 <= s)%Q -> (s <= t)%Q -> (rsi_qpow_nat s k <= rsi_qpow_nat t k)%Q.
Proof.
  induction k as [|k IH]; intros s t Hs Hst; cbn [rsi_qpow_nat]; [apply Qle_refl |].
  apply Qmult_le_compat_nonneg.
  + split; [exact Hs | exact Hst].
  + split; [apply rsi_qpow_nat_pos; exact Hs | apply IH; assumption].
Qed.

(* G3-3a: Monotonicity of rsi_atanhQ_sum in the argument t >= 0. *)
Lemma rsi_atanhQ_sum_mono_t : forall (K : nat) (s t : Q),
  (0 <= s)%Q -> (s <= t)%Q -> (rsi_atanhQ_sum K s <= rsi_atanhQ_sum K t)%Q.
Proof.
  induction K as [|k IH]; intros s t Hs Hst; cbn [rsi_atanhQ_sum]; [apply Qle_refl |].
  rewrite Qred_correct, Qred_correct.
  apply rsi_Qplus_le_compat.
  + apply IH; assumption.
  + apply Qmult_le_compat_nonneg.
    * split; [apply rsi_qpow_nat_pos; exact Hs | apply outer_qpow_nat_mono; assumption].
    * split; [apply rsi_recipQ_pos | apply Qle_refl].
Qed.

Lemma rsi_atanhQ_sum_step_le : forall (k : nat) (t : Q),
  (0 <= t)%Q -> (rsi_atanhQ_sum k t <= rsi_atanhQ_sum (S k) t)%Q.
Proof.
  intros k t Ht; cbn [rsi_atanhQ_sum]; rewrite Qred_correct.
  apply rsi_Qle_plus_r.
  apply Qmult_le_0_compat.
  - apply rsi_qpow_nat_pos; exact Ht.
  - apply rsi_recipQ_pos.
Qed.

(* G3-3b: Monotonicity of rsi_atanhQ_sum in the truncation depth K. *)
Lemma rsi_atanhQ_sum_mono_K : forall (K1 K2 : nat) (t : Q),
  (K1 <= K2)%nat -> (0 <= t)%Q -> (rsi_atanhQ_sum K1 t <= rsi_atanhQ_sum K2 t)%Q.
Proof.
  intros K1 K2 t Hle Ht; induction Hle as [|k Hle IH]; [apply Qle_refl |].
  apply (Qle_trans _ (rsi_atanhQ_sum k t) _ IH).
  apply rsi_atanhQ_sum_step_le; exact Ht.
Qed.

Lemma outer_atanhQ_sum5_eq : forall t : Q,
  (rsi_atanhQ_sum 5%nat t
   == rsi_qpow_nat t 1%nat
      + rsi_qpow_nat t 3%nat * (1 # 3)
      + rsi_qpow_nat t 5%nat * (1 # 5)
      + rsi_qpow_nat t 7%nat * (1 # 7)
      + rsi_qpow_nat t 9%nat * (1 # 9))%Q.
Proof.
  intro t; cbn [rsi_atanhQ_sum]; rewrite !Qred_correct; cbn [Nat.mul Nat.add];
  assert (Hr0 : (rsi_recipQ 0%nat == 1)%Q)
    by (unfold rsi_recipQ, rsi_QofN, Qinv, Qeq; cbn; lia);
  assert (Hr2 : (rsi_recipQ 2%nat == 1 # 3)%Q)
    by (unfold rsi_recipQ, rsi_QofN, Qinv, Qeq; cbn; lia);
  assert (Hr4 : (rsi_recipQ 4%nat == 1 # 5)%Q)
    by (unfold rsi_recipQ, rsi_QofN, Qinv, Qeq; cbn; lia);
  assert (Hr6 : (rsi_recipQ 6%nat == 1 # 7)%Q)
    by (unfold rsi_recipQ, rsi_QofN, Qinv, Qeq; cbn; lia);
  assert (Hr8 : (rsi_recipQ 8%nat == 1 # 9)%Q)
    by (unfold rsi_recipQ, rsi_QofN, Qinv, Qeq; cbn; lia);
  rewrite Hr0, Hr2, Hr4, Hr6, Hr8; ring.
Qed.

(* ==================== Section 3. G3-4: strip ratio monotonicity ==================== *)

(* The lower-direction dual of the green hstep_strip_apply ratio step:
   a row whose 1024-power sits under 2^r * D^1024 carries a split
   quotient under rsi_tq_p p.  Every giant-power step below is an
   explicit rewrite / mono-lemma application on atomic monomials; the
   single lia call at the end runs on a context cleared of every
   1024-exponent hypothesis. *)
Lemma outer_strip_ratio_t : forall (p N_r D : Z),
  (2 <= p)%Z -> (0 < D)%Z -> (D <= N_r)%Z ->
  (Z.pow N_r 1024%Z
   <= Z.pow 2%Z (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z * Z.pow D 1024%Z)%Z ->
  (rsi_QofZ (N_r - D)%Z / rsi_QofZ (N_r + D)%Z <= rsi_tq_p p)%Q.
Proof.
  intros p N_r D Hp2 HD HDN Hpow.
  pose proof (Z.lt_le_trans 0%Z D%Z N_r%Z HD HDN) as HNr.
  assert (Hp0 : (0 < p)%Z) by lia.
  assert (Hl0 : (0 <= Z.log2 p)%Z) by apply Z.log2_nonneg.
  assert (H2l_nn : (0 <= Z.pow 2%Z (Z.log2 p))%Z).
  { apply Z.pow_nonneg. lia. }
  destruct (Z.log2_spec p Hp0) as [Hp_lo _].
  assert (Hpg_pos : (0 < Z.pow p 1024%Z)%Z)
    by (apply Z.pow_pos_nonneg; [exact Hp0 | lia]).
  (* the unified band-edge fact g >= 1024 * l *)
  assert (Hg_lo : (1024 * Z.log2 p <= Z.log2 (Z.pow p 1024%Z))%Z).
  { apply (proj1 (Z.log2_le_pow2 (Z.pow p 1024%Z) (1024 * Z.log2 p)%Z Hpg_pos)).
    rewrite (Z.mul_comm 1024%Z (Z.log2 p)).
    rewrite Z.pow_mul_r by lia.
    apply Z.pow_le_mono_l. split.
    - apply Z.pow_nonneg. lia.
    - exact Hp_lo. }
  destruct (Z.log2_spec (Z.pow p 1024%Z) Hpg_pos) as [Hpg_lo _].
  assert (Hr0 : (0 <= Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z) by lia.
  assert (H1024l_nn : (0 <= 1024 * Z.log2 p)%Z) by lia.
  (* the key scale fact in the band-first exponent form, via pure applies *)
  assert (Hkey : (Z.pow 2%Z ((Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)
                             + 1024 * Z.log2 p)%Z <= Z.pow p 1024%Z)%Z).
  { apply Z.le_trans with (Z.pow 2%Z (Z.log2 (Z.pow p 1024%Z)))%Z.
    - apply Z.pow_le_mono_r; [lia | lia].
    - exact Hpg_lo. }
  (* atomic rewrite fuel: (2^l)^1024 == 2^(1024*l) and the g-split *)
  assert (E1024 : (Z.pow (Z.pow 2%Z (Z.log2 p)) 1024%Z
                   = Z.pow 2%Z (1024 * Z.log2 p)%Z)%Z).
  { rewrite (Z.mul_comm 1024%Z (Z.log2 p)).
    symmetry. apply Z.pow_mul_r.
    - exact Hl0.
    - lia. }
  assert (Eg : (Z.pow 2%Z (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z
                * Z.pow 2%Z (1024 * Z.log2 p)%Z
                = Z.pow 2%Z ((Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)
                             + 1024 * Z.log2 p)%Z)%Z).
  { symmetry. apply Z.pow_add_r.
    - exact Hr0.
    - exact H1024l_nn. }
  (* the descent: N_r * 2^l <= D * p, by contradiction inside the 1024-power *)
  assert (Hstep2 : (Z.pow N_r 1024%Z * Z.pow (Z.pow 2%Z (Z.log2 p)) 1024%Z
                    <= Z.pow D 1024%Z * Z.pow p 1024%Z)%Z).
  { apply Z.le_trans with ((Z.pow 2%Z (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z
                            * Z.pow D 1024%Z)
                           * Z.pow (Z.pow 2%Z (Z.log2 p)) 1024%Z)%Z.
    - apply Z.mul_le_mono_nonneg_r.
      + apply Z.pow_nonneg. exact H2l_nn.
      + exact Hpow.
    - rewrite E1024.
      rewrite <- Z.mul_assoc.
      rewrite (Z.mul_comm (Z.pow 2%Z (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z)
                          (Z.pow D 1024%Z * Z.pow 2%Z (1024 * Z.log2 p)%Z)).
      rewrite <- Z.mul_assoc.
      rewrite (Z.mul_comm (Z.pow 2%Z (1024 * Z.log2 p)%Z)
                          (Z.pow 2%Z (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z)).
      rewrite Eg.
      apply Z.mul_le_mono_nonneg_l.
      + apply Z.pow_nonneg. lia.
      + exact Hkey. }
  assert (HN2l_le : (N_r * Z.pow 2%Z (Z.log2 p) <= D * p)%Z).
  { destruct (Z_le_gt_dec (N_r * Z.pow 2%Z (Z.log2 p)) (D * p)) as [Hle | Hgt].
    - exact Hle.
    - exfalso.
      assert (Hc1 : (Z.pow (D * p)%Z 1024%Z
                     < Z.pow (N_r * Z.pow 2%Z (Z.log2 p)) 1024%Z)%Z).
      { apply Z.pow_lt_mono_l.
        - lia.
        - split; [apply Z.mul_nonneg_nonneg; lia | lia]. }
      rewrite (Z.pow_mul_l D p 1024%Z) in Hc1.
      rewrite (Z.pow_mul_l N_r (Z.pow 2%Z (Z.log2 p)) 1024%Z) in Hc1.
      exact (Z.lt_irrefl (Z.pow D 1024%Z * Z.pow p 1024%Z)
              (Z.lt_le_trans _ _ _ Hc1 Hstep2)). }
  (* Q transport: cross-multiply the two positive-denominator quotients *)
  unfold rsi_tq_p, Qdiv.
  assert (Hbp : (0 < rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)%Q)
    by apply (outer_QofZ_add_pos p (Z.pow 2%Z (Z.log2 p)) Hp0 H2l_nn).
  assert (Hdp : (0 < rsi_QofZ (N_r + D)%Z)%Q)
    by apply (outer_QofZ_add_pos N_r D HNr (Z.lt_le_incl 0%Z D%Z HD)).
  assert (Hbnz : (~ rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0%Q _ Hbp); symmetry; exact Hz).
  assert (Hdnz : (~ rsi_QofZ (N_r + D)%Z == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0%Q _ Hdp); symmetry; exact Hz).
  assert (Hbdp : (0 < rsi_QofZ (N_r + D)%Z * rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)%Q)
    by (apply outer_Qmult_pos; assumption).
  apply (proj1 (Qmult_le_r _ _ (rsi_QofZ (N_r + D)%Z * rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)
                  Hbdp)).
  assert (EL : ((rsi_QofZ (N_r - D)%Z * / rsi_QofZ (N_r + D)%Z)
                * (rsi_QofZ (N_r + D)%Z * rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)
                == rsi_QofZ ((N_r - D) * (p + Z.pow 2%Z (Z.log2 p)))%Z)%Q).
  { rewrite outer_QofZ_mul.
    assert (E1 : ((rsi_QofZ (N_r - D)%Z * / rsi_QofZ (N_r + D)%Z)
                  * (rsi_QofZ (N_r + D)%Z * rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)
                  == rsi_QofZ (N_r - D)%Z
                     * (rsi_QofZ (N_r + D)%Z * / rsi_QofZ (N_r + D)%Z)
                     * rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)%Q) by ring.
    rewrite E1, (Qmult_inv_r _ Hdnz). ring. }
  assert (ER : ((rsi_QofZ (p - Z.pow 2%Z (Z.log2 p))%Z
                 * / rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)
                * (rsi_QofZ (N_r + D)%Z * rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)
                == rsi_QofZ ((p - Z.pow 2%Z (Z.log2 p)) * (N_r + D))%Z)%Q).
  { rewrite outer_QofZ_mul.
    assert (E1 : ((rsi_QofZ (p - Z.pow 2%Z (Z.log2 p))%Z
                   * / rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)
                  * (rsi_QofZ (N_r + D)%Z * rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)
                  == rsi_QofZ (p - Z.pow 2%Z (Z.log2 p))%Z
                     * (rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z
                        * / rsi_QofZ (p + Z.pow 2%Z (Z.log2 p))%Z)
                     * rsi_QofZ (N_r + D)%Z)%Q) by ring.
    rewrite E1, (Qmult_inv_r _ Hbnz). ring. }
  rewrite EL, ER.
  apply outer_QofZ_le.
  assert (Hdiff : ((N_r - D) * (p + Z.pow 2%Z (Z.log2 p))
                   - (p - Z.pow 2%Z (Z.log2 p)) * (N_r + D)
                   = 2 * (N_r * Z.pow 2%Z (Z.log2 p) - D * p))%Z) by ring.
  clear - HN2l_le Hdiff. lia.
Qed.

(* ==================== Section 4. Abstract row predicate and the generic table mechanism ==================== *)

Record outer_row : Set := MkOuterRow
  { outer_row_r  : Z;
    outer_row_Nr : Z;
    outer_row_t  : Q }.

(* The abstract row predicate, in exact Qle / Zle form.  Giant powers
   stay atomic: this Prop is constructed structurally by the Section 5
   glue (via outer_row_check_pass_sound's raw-premise packer) and
   consumed by it through its two named conjuncts. *)
Definition outer_strip_row_ok (r N_r : Z) (t : Q) : Prop :=
  (Z.pow N_r 1024%Z <= Z.pow 2%Z r * Z.pow outer_D 1024%Z)%Z
  /\ (rsi_QofZ r * outer_c_lo
      <= 1024 * (outer_c_mid - outer_c_lo)
         + 1024 * 2 * rsi_atanhQ_sum 5%nat t)%Q.

(* The row-passing bundle consumed by the Section 5 glue: the abstract
   predicate, the scale floor D <= N_r (needed by outer_strip_ratio_t
   and to derive 0 <= t), and the Qeq pinning the row's tangent to the
   split quotient (needed to carry the row bound onto rsi_tq_p p). *)
Definition outer_row_pass (r N_r : Z) (t : Q) : Prop :=
  outer_strip_row_ok r N_r t
  /\ (outer_D <= N_r)%Z
  /\ ((t == rsi_QofZ (N_r - outer_D)%Z / rsi_QofZ (N_r + outer_D)%Z)%Q).

(* The concrete boolean row check.  Each conjunct is a single kernel
   comparison: the q-shard data leaves discharge all four by vm_compute
   row verdicts, invert the andb tree on the concrete constructor, and
   feed the four raw facts to outer_row_check_pass_sound below.  No
   proof in this leaf ever evaluates these giant powers. *)
Definition outer_row_check (row : outer_row) : bool :=
  andb (Z.leb (Z.pow (outer_row_Nr row) 1024%Z)
              (Z.pow 2%Z (outer_row_r row) * Z.pow outer_D 1024%Z))
       (andb (Z.leb outer_D (outer_row_Nr row))
             (andb (Qeq_bool (outer_row_t row)
                             (rsi_QofZ (outer_row_Nr row - outer_D)%Z
                              / rsi_QofZ (outer_row_Nr row + outer_D)%Z))
                   (Qle_bool (rsi_QofZ (outer_row_r row) * outer_c_lo)
                             (1024 * (outer_c_mid - outer_c_lo)
                              + 1024 * 2 * rsi_atanhQ_sum 5%nat
                                             (outer_row_t row))))).

(* The row-passing bundle packer.  Premises are the four RAW component
   facts in their native Z.le / Z.eq / Qle forms — the proof term is a
   single structural conjunction, so the kernel check is one syntactic
   pass with zero conversion casts (the previous unfold-in-hypothesis
   form hung the kernel for the full 1200s budget on the giant-power
   casts).  Protocol for the q-shard data leaves: from a vm_compute
   verdict  outer_row_check (MkOuterRow r n t) = true  run
   `unfold outer_row_check in H` (iota-complete on the constructor),
   invert the andb tree with Bool.andb_true_iff three times, and feed
   the four booleans to  Z.leb_le / Z.leb_le / Qeq_bool_iff /
   Qle_bool_iff  to obtain exactly these four premises. *)
Lemma outer_row_check_pass_sound :
  forall (r N_r : Z) (t : Q),
    (Z.pow N_r 1024%Z <= Z.pow 2%Z r * Z.pow outer_D 1024%Z)%Z ->
    (outer_D <= N_r)%Z ->
    (t == rsi_QofZ (N_r - outer_D)%Z / rsi_QofZ (N_r + outer_D)%Z)%Q ->
    (rsi_QofZ r * outer_c_lo
     <= 1024 * (outer_c_mid - outer_c_lo)
        + 1024 * 2 * rsi_atanhQ_sum 5%nat t)%Q ->
    outer_row_pass r N_r t.
Proof.
  intros r N_r t Hpow HDN Heq Hle.
  exact (conj (conj Hpow Hle) (conj HDN Heq)).
Qed.

(* The generic table mechanism: a marching verifier over a list of row
   triples, generic in the row checker.  The index alignment is itself
   part of the verdict, so a checked table carries its own band ids. *)
Fixpoint outer_check_all (rowok : outer_row -> bool) (idx : Z)
         (tbl : list outer_row) : bool :=
  match tbl with
  | nil => true
  | row :: rest =>
      andb (andb (Z.eqb (outer_row_r row) idx) (rowok row))
           (outer_check_all rowok (idx + 1)%Z rest)
  end.

Lemma outer_check_all_app : forall (rowok : outer_row -> bool)
                                   (l1 l2 : list outer_row) (idx : Z),
  outer_check_all rowok idx (l1 ++ l2) =
  andb (outer_check_all rowok idx l1)
       (outer_check_all rowok (idx + Z.of_nat (length l1))%Z l2).
Proof.
  intros rowok l1; induction l1 as [| row0 rest IH]; intros l2 idx.
  - cbn [app length outer_check_all].
    change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r. reflexivity.
  - cbn [app outer_check_all] in *. cbn [length] in *.
    rewrite IH, Bool.andb_assoc.
    f_equal. f_equal.
    rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma outer_check_all_nth : forall (rowok : outer_row -> bool)
                                   (tbl : list outer_row) (idx : Z)
                                   (k : nat) (row : outer_row),
  outer_check_all rowok idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_row_r row = (idx + Z.of_nat k)%Z /\ rowok row = true.
Proof.
  intros rowok tbl; induction tbl as [| row0 rest IH];
    intros idx k row Hchk Hnth.
  - destruct k; discriminate.
  - cbn [outer_check_all] in Hchk.
    apply andb_true_iff in Hchk; destruct Hchk as [Hhd Htl].
    apply andb_true_iff in Hhd; destruct Hhd as [Hidx_b Hrow_b].
    destruct k as [| k'].
    + cbn [nth_error] in Hnth. injection Hnth as Hrow0. subst row0.
      rewrite Z.eqb_eq in Hidx_b.
      change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r.
      split; [exact Hidx_b | exact Hrow_b].
    + cbn [nth_error] in Hnth.
      pose proof (IH (idx + 1)%Z k' row Htl Hnth) as [Hr Hb].
      replace (idx + Z.of_nat (S k'))%Z with ((idx + 1) + Z.of_nat k')%Z
        by (rewrite Nat2Z.inj_succ; lia).
      split; [exact Hr | exact Hb].
Qed.

(* ==================== Section 5. The table glue: full-range pin ==================== *)

(* The giant-power consumer of the glue, packaged as a top-level wrapper:
   its hypothesis carries the bundle through the opaque outer_strip_row_ok
   head (micromega never sees the monomials inside it), its body
   destructs locally and applies outer_strip_ratio_t with zero solver
   calls, and its conclusion is a small Q inequality. *)
Lemma outer_row_ratio_transfer : forall (Nr r p : Z),
  (2 <= p)%Z ->
  r = (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z ->
  (Z.pow Nr 1024%Z <= Z.pow 2%Z r * Z.pow outer_D 1024%Z)%Z ->
  (outer_D <= Nr)%Z ->
  (rsi_QofZ (Nr - outer_D)%Z / rsi_QofZ (Nr + outer_D)%Z <= rsi_tq_p p)%Q.
Proof.
  intros Nr r p Hp2 Hreq Hpow HDN. rewrite Hreq in Hpow.
  exact (outer_strip_ratio_t p Nr outer_D Hp2 outer_D_pos HDN Hpow).
Qed.

(* From the row-passing hypothesis over all bands [0, 1024) the glue
   proves, for every p >= 2, the full-range lower pin
   log2(p^1024) * c_lo <= 1024 * rsi_prime_lnub p (blueprint v2 section
   2.2 steps [1]-[4]): the band index rb = log2(p^1024) - 1024 * l
   satisfies 0 <= rb < 1024 with l = log2 p >= 1; the row at band rb is
   consumed through its opaque outer_strip_row_ok head; atanh monotone
   in t and in depth K carries the row tangent onto rsi_tq_p p at depth
   20 topped by the nonnegative tail; the unified surplus 1024 *
   (c_mid - c_lo) is absorbed by l >= 1 and c_mid <= ln2_hi; the closing
   combination is an explicit Qle_trans chain, so no solver ever runs on
   a 1024-exponent atom. *)
Theorem outer_strip_lb_pin_of_table :
  forall rowOf : Z -> outer_row,
    (forall r : Z, (0 <= r < 1024)%Z ->
       outer_row_pass r (outer_row_Nr (rowOf r)) (outer_row_t (rowOf r))) ->
    forall p : Z, (2 <= p)%Z ->
    (rsi_QofZ (Z.log2 (Z.pow p 1024%Z)) * outer_c_lo
     <= 1024 * rsi_prime_lnub p)%Q.
Proof.
  intros rowOf Htbl p Hp2.
  assert (Hp0 : (0 < p)%Z) by lia.
  assert (Hl0 : (0 <= Z.log2 p)%Z) by apply Z.log2_nonneg.
  assert (Hl1 : (1 <= Z.log2 p)%Z).
  { exact (Z.log2_le_mono 2%Z p Hp2). }
  pose proof (rsi_tq_p_ge0 p Hp0) as Htq0.
  pose proof (rsi_tq_p_lt1 p Hp0) as Htq1.
  pose proof outer_D_pos as HDpos.
  assert (HpB_pos : (0 < Z.pow p 1024%Z)%Z)
    by (apply Z.pow_pos_nonneg; [exact Hp0 | lia]).
  destruct (Z.log2_spec p Hp0) as [Hp_lo Hp_hi].
  (* band edges: 1024 * l <= g < 1024 * (l + 1) *)
  assert (Hg_lo : (1024 * Z.log2 p <= Z.log2 (Z.pow p 1024%Z))%Z).
  { apply (proj1 (Z.log2_le_pow2 (Z.pow p 1024%Z) (1024 * Z.log2 p)%Z HpB_pos)).
    rewrite (Z.mul_comm 1024%Z (Z.log2 p)).
    rewrite Z.pow_mul_r by lia.
    apply Z.pow_le_mono_l. split.
    - apply Z.pow_nonneg. lia.
    - exact Hp_lo. }
  assert (Hg_hi : (Z.log2 (Z.pow p 1024%Z) < 1024 * Z.succ (Z.log2 p))%Z).
  { apply (proj1 (Z.log2_lt_pow2 (Z.pow p 1024%Z)
                    (1024 * Z.succ (Z.log2 p))%Z HpB_pos)).
    rewrite (Z.mul_comm 1024%Z (Z.succ (Z.log2 p))).
    rewrite Z.pow_mul_r by lia.
    apply Z.pow_lt_mono_l.
    - lia.
    - split; [lia | exact Hp_hi]. }
  assert (Hr0 : (0 <= Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z) by lia.
  assert (HrB : (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p < 1024)%Z) by lia.
  assert (Hreq : Z.log2 (Z.pow p 1024%Z)
                 = (1024 * Z.log2 p
                    + (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p))%Z) by lia.
  set (rb := (Z.log2 (Z.pow p 1024%Z) - 1024 * Z.log2 p)%Z) in *.
  (* the row at band rb, consumed through its opaque bundle head *)
  pose proof (Htbl rb ltac:(split; [lia | lia])) as Hpass.
  destruct Hpass as [Hrowok [HDN Hteq]].
  set (N_r := outer_row_Nr (rowOf rb)) in *.
  set (t_r := outer_row_t (rowOf rb)) in *.
  pose proof (proj2 Hrowok) as Hlog.
  assert (Hquot0 : (0 <= rsi_QofZ (N_r - outer_D)%Z
                             / rsi_QofZ (N_r + outer_D)%Z)%Q).
  { unfold Qdiv. apply Qmult_le_0_compat.
    - apply outer_QofZ_le. lia.
    - apply Qinv_le_0_compat. apply rsi_QofZ_pos. lia. }
  (* atanh transport: depth 5 at the row tangent <= depth 20 at tq_p *)
  assert (Ha5 : (rsi_atanhQ_sum 5%nat t_r
                 <= rsi_atanhQ_sum 20%nat (rsi_tq_p p))%Q).
  { apply (Qle_trans _ (rsi_atanhQ_sum 5%nat (rsi_tq_p p))).
    - apply rsi_atanhQ_sum_mono_t.
      + rewrite Hteq. exact Hquot0.
      + apply (Qle_trans _
                 (rsi_QofZ (N_r - outer_D)%Z / rsi_QofZ (N_r + outer_D)%Z)).
        * apply rsi_qeq_imp_le. exact Hteq.
        * exact (outer_row_ratio_transfer N_r rb p Hp2 eq_refl
                   (proj1 Hrowok) HDN).
    - apply rsi_atanhQ_sum_mono_K; [lia | exact Htq0]. }
  (* the unified surplus: c_mid - c_lo + l * c_lo <= l * ln2_hi *)
  assert (HQ1 : (rsi_QofZ 1%Z == 1)%Q)
    by (unfold rsi_QofZ, Qeq; cbn [Qnum Qden]; lia).
  assert (Hq1 : (1 <= rsi_QofZ (Z.log2 p))%Q).
  { rewrite <- HQ1. apply outer_QofZ_le. exact Hl1. }
  assert (Hfac : (rsi_QofZ (Z.log2 p) * (rsi_ln2_hi - outer_c_lo)
                  == rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                     - rsi_QofZ (Z.log2 p) * outer_c_lo)%Q) by ring.
  assert (Hregrp : (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                    - rsi_QofZ (Z.log2 p) * outer_c_lo
                    + rsi_QofZ (Z.log2 p) * outer_c_lo
                    == rsi_QofZ (Z.log2 p) * rsi_ln2_hi)%Q) by ring.
  assert (Hclo : (outer_c_lo <= rsi_ln2_hi)%Q).
  { apply (Qle_trans outer_c_lo outer_c_mid rsi_ln2_hi).
    - apply outer_c_lo_le_c_mid.
    - apply outer_c_mid_le_ln2_hi. }
  assert (Hposdiff : (0 <= rsi_ln2_hi - outer_c_lo)%Q).
  { assert (Esub : (rsi_ln2_hi - outer_c_lo == rsi_ln2_hi + - outer_c_lo)%Q) by ring.
    rewrite Esub.
    apply (proj1 (Qle_minus_iff outer_c_lo rsi_ln2_hi)). exact Hclo. }
  assert (Hsur : (outer_c_mid - outer_c_lo + rsi_QofZ (Z.log2 p) * outer_c_lo
                  <= rsi_QofZ (Z.log2 p) * rsi_ln2_hi)%Q).
  { apply (Qle_trans _ (rsi_QofZ (Z.log2 p) * (rsi_ln2_hi - outer_c_lo)
                        + rsi_QofZ (Z.log2 p) * outer_c_lo)%Q).
    - apply rsi_Qplus_le_compat.
      + apply (Qle_trans (outer_c_mid - outer_c_lo) (rsi_ln2_hi - outer_c_lo)
                         (rsi_QofZ (Z.log2 p) * (rsi_ln2_hi - outer_c_lo))).
        * apply (proj2 (Qle_minus_iff (outer_c_mid - outer_c_lo)
                                      (rsi_ln2_hi - outer_c_lo))).
          assert (Esub2 : (rsi_ln2_hi - outer_c_lo
                           + - (outer_c_mid - outer_c_lo)
                           == rsi_ln2_hi + - outer_c_mid)%Q) by ring.
          rewrite Esub2.
          apply (proj1 (Qle_minus_iff outer_c_mid rsi_ln2_hi)).
          apply outer_c_mid_le_ln2_hi.
        * apply (Qle_trans _ (1 * (rsi_ln2_hi - outer_c_lo))%Q).
          -- rewrite (Qmult_1_l (rsi_ln2_hi - outer_c_lo)). apply Qle_refl.
          -- apply Qmult_le_compat_r.
             ++ exact Hq1.
             ++ exact Hposdiff.
      + apply Qle_refl.
    - rewrite Hfac. apply rsi_qeq_imp_le. exact Hregrp. }
  assert (H1024pos : (0 <= 1024)%Q) by (unfold Qle; cbn [Qnum Qden]; lia).
  assert (Hscaled : ((outer_c_mid - outer_c_lo
                      + rsi_QofZ (Z.log2 p) * outer_c_lo) * 1024
                    <= (rsi_QofZ (Z.log2 p) * rsi_ln2_hi) * 1024)%Q)
    by (apply Qmult_le_compat_r; [exact Hsur | exact H1024pos]).
  assert (HEQL : ((outer_c_mid - outer_c_lo
                   + rsi_QofZ (Z.log2 p) * outer_c_lo) * 1024
                  == 1024 * rsi_QofZ (Z.log2 p) * outer_c_lo
                     + 1024 * (outer_c_mid - outer_c_lo))%Q) by ring.
  assert (HEQR : ((rsi_QofZ (Z.log2 p) * rsi_ln2_hi) * 1024
                  == 1024 * rsi_QofZ (Z.log2 p) * rsi_ln2_hi)%Q) by ring.
  assert (Gmid : (1024 * rsi_QofZ (Z.log2 p) * outer_c_lo
                  + 1024 * (outer_c_mid - outer_c_lo)
                  <= 1024 * rsi_QofZ (Z.log2 p) * rsi_ln2_hi)%Q).
  { apply (Qle_trans _ ((outer_c_mid - outer_c_lo
                         + rsi_QofZ (Z.log2 p) * outer_c_lo) * 1024)%Q).
    - apply rsi_qeq_imp_le. apply Qeq_sym. exact HEQL.
    - apply (Qle_trans _ (rsi_QofZ (Z.log2 p) * rsi_ln2_hi * 1024)%Q).
      + exact Hscaled.
      + apply rsi_qeq_imp_le. exact HEQR. }
  (* atanh side: depth 5 at t_r <= depth 20 + nonnegative tail, scaled *)
  pose proof (rsi_atanhQ_tail_pos 20%nat (rsi_tq_p p) Htq0 Htq1) as Htlpos.
  assert (HAT : (rsi_atanhQ_sum 5%nat t_r
                 <= rsi_atanhQ_sum 20%nat (rsi_tq_p p)
                 + rsi_atanhQ_tail 20%nat (rsi_tq_p p))%Q).
  { apply (Qle_trans _ (rsi_atanhQ_sum 20%nat (rsi_tq_p p))).
    - exact Ha5.
    - apply rsi_Qle_plus_r. exact Htlpos. }
  assert (Hscalelog : (1024 * 2 * rsi_atanhQ_sum 5%nat t_r
                       <= 1024 * 2 * (rsi_atanhQ_sum 20%nat (rsi_tq_p p)
                                      + rsi_atanhQ_tail 20%nat (rsi_tq_p p)))%Q).
  { rewrite (Qmult_comm (1024 * 2)%Q (rsi_atanhQ_sum 5%nat t_r)).
    rewrite (Qmult_comm (1024 * 2)%Q (rsi_atanhQ_sum 20%nat (rsi_tq_p p)
                                      + rsi_atanhQ_tail 20%nat (rsi_tq_p p))).
    apply Qmult_le_compat_r; [exact HAT | exact H1024pos]. }
  assert (Eexpand : (1024 * (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                            + 2 * (rsi_atanhQ_sum 20%nat (rsi_tq_p p)
                                   + rsi_atanhQ_tail 20%nat (rsi_tq_p p)))
                     == 1024 * rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                        + 1024 * 2 * (rsi_atanhQ_sum 20%nat (rsi_tq_p p)
                                      + rsi_atanhQ_tail 20%nat (rsi_tq_p p)))%Q)
    by exact (outer_Qscale_mix_distr 1024 (rsi_QofZ (Z.log2 p)) rsi_ln2_hi 2
                (rsi_atanhQ_sum 20%nat (rsi_tq_p p)
                 + rsi_atanhQ_tail 20%nat (rsi_tq_p p))).
  assert (E1 : (rsi_QofZ (Z.log2 (Z.pow p 1024%Z))
                == 1024 * rsi_QofZ (Z.log2 p)
                   + rsi_QofZ rb)%Q).
  { assert (H1024q : (rsi_QofZ 1024%Z == 1024)%Q)
      by (unfold rsi_QofZ, Qeq; cbn [Qnum Qden]; lia).
    rewrite Hreq.
    rewrite (rsi_QofZ_add_eq (1024 * Z.log2 p)%Z rb).
    rewrite outer_QofZ_mul. rewrite H1024q. reflexivity. }
  assert (Eg1 : ((1024 * rsi_QofZ (Z.log2 p) + rsi_QofZ rb) * outer_c_lo
                 == 1024 * rsi_QofZ (Z.log2 p) * outer_c_lo
                    + rsi_QofZ rb * outer_c_lo)%Q)
    by exact (outer_Qmult_distr_r (1024 * rsi_QofZ (Z.log2 p))
                (rsi_QofZ rb) outer_c_lo).
  assert (Eassoc : (1024 * rsi_QofZ (Z.log2 p) * outer_c_lo
                    + (1024 * (outer_c_mid - outer_c_lo)
                       + 1024 * 2 * rsi_atanhQ_sum 5%nat t_r)
                    == 1024 * rsi_QofZ (Z.log2 p) * outer_c_lo
                       + 1024 * (outer_c_mid - outer_c_lo)
                       + 1024 * 2 * rsi_atanhQ_sum 5%nat t_r)%Q)
    by (apply Qplus_assoc).
  (* closing combination: explicit Qle chain, zero solver calls *)
  unfold rsi_prime_lnub. rewrite Qred_correct. rewrite E1, Eg1.
  apply (Qle_trans _ (1024 * rsi_QofZ (Z.log2 p) * outer_c_lo
                      + (1024 * (outer_c_mid - outer_c_lo)
                         + 1024 * 2 * rsi_atanhQ_sum 5%nat t_r))%Q).
  - apply rsi_Qplus_le_compat.
    + apply Qle_refl.
    + exact Hlog.
  - rewrite Eassoc, Eexpand.
    apply rsi_Qplus_le_compat; [exact Gmid | exact Hscalelog].
Qed.

(* ==================== Section 6. Assumption audit ==================== *)

Print Assumptions outer_D_pos.
Print Assumptions outer_capB.
Print Assumptions outer_ppow_cap.
Print Assumptions outer_c_mid_le_ln2_hi.
Print Assumptions outer_c_lo_le_c_mid.
Print Assumptions outer_bonus_eq.
Print Assumptions outer_Z_of_nat_1024.
Print Assumptions outer_QofZ_mul.
Print Assumptions outer_QofZ_le.
Print Assumptions outer_Qmult_pos.
Print Assumptions outer_qpow_nat_mono.
Print Assumptions rsi_atanhQ_sum_mono_t.
Print Assumptions rsi_atanhQ_sum_step_le.
Print Assumptions rsi_atanhQ_sum_mono_K.
Print Assumptions outer_atanhQ_sum5_eq.
Print Assumptions outer_strip_ratio_t.
Print Assumptions outer_row_check_pass_sound.
Print Assumptions outer_check_all_app.
Print Assumptions outer_check_all_nth.
Print Assumptions outer_row_ratio_transfer.
Print Assumptions outer_strip_lb_pin_of_table.
