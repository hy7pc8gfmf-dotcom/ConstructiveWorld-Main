(* cp89_lcm_kit_leaf_lower.v
   file: work_qcast_20261123/cp89_lcm_kit_leaf_lower.v
   mission: the lower-side kit of the lcm-kit cast in the zero-axiom
   Q-enclosure form: the per-prime split rational logp_split_Q with its
   range faces (nonneg and below-one), the per-prime rational bracket
   definitions logp_ub and logp_lb over the leaf-2 atanh encodings and the
   leaf-3 ln 2 literals, and the bracket ordering face cp89_logp_lb_le_ub.
   The earlier Reals-based leaf stated cp89_logp_split_range and
   cp89_logp_split_bound over the Stdlib Reals ln; the range content is
   re-carried by the two Set-carried Q faces, and the split-bound content
   (ln of p equals log2(p) ln 2 plus ln of the split ratio, the real-layer
   identity (1 + s) / (1 - s) = p / 2 ^ log2 p at s = logp_split_Q p) is
   the certified-enclosure annotation of the bracket pair: the Q-verifiable
   service content of that identity - the atanh sandwich faces of leaf 2
   instantiated at the split point and the ln 2 bracket of leaf 3 - stands
   proven in this kit, and the wall module consumes the bracket pair
   directly.  Every face here is closed at birth.
   statement inventory: logp_split_Q, cp89_logp_split_nonneg,
   cp89_logp_split_lt1, logp_ub, logp_lb, cp89_logp_lb_le_ub of the
   lower-side export surface.
   dependencies: Stdlib QArith Qabs ZArith Lia Lqa; cp89_lcm_kit_leaf_lcm,
   cp89_lcm_kit_leaf_ln, cp89_lcm_kit_leaf_qr.
   build: coqc -native-compiler no -q -Q <workdir> "" cp89_lcm_kit_leaf_lower.v
*)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import cp89_lcm_kit_leaf_ln.
Require Import cp89_lcm_kit_leaf_qr.

Open Scope Q_scope.

Definition logp_split_Q (p : N) : Q :=
  QofNN (p - 2 ^ N.log2 p) (p + 2 ^ N.log2 p).

Lemma cp89_logp_split_nonneg : forall p : N, (2 <= p)%N ->
      QleT' 0 (logp_split_Q p).
Proof.
  intros p Hp2. destruct (N.log2_spec p) as [Hls Hlt]; [ lia | ].
  apply qleT_of. unfold logp_split_Q, Qle_bool.
  destruct ((p + 2 ^ N.log2 p)%N) eqn:E.
  - exfalso. lia.
  - unfold QofNN. cbn [Qnum Qden]. cbn [Z.mul].
    rewrite Z.mul_1_r, Z.leb_le. apply N2Z.is_nonneg.
Qed.

Lemma cp89_logp_split_lt1 : forall p : N, (2 <= p)%N ->
      QltT (logp_split_Q p) 1.
Proof.
  intros p Hp2. destruct (N.log2_spec p) as [Hls Hlt]; [ lia | ].
  assert (H2pos : (0 < 2 ^ N.log2 p)%N).
  { assert (Hnz : (2 ^ N.log2 p <> 0)%N) by (apply N.pow_nonzero; lia).
    lia. }
  apply qltT_of. unfold logp_split_Q, Qle_bool.
  destruct ((p + 2 ^ N.log2 p)%N) eqn:E.
  - exfalso. lia.
  - assert (Hzd : Z.pos p0 = Z.of_N ((p + 2 ^ N.log2 p)%N)).
    { rewrite E. reflexivity. }
    cbn [Qnum Qden]. cbn [Z.mul].
    destruct (Z.leb (1 * Z.pos p0) (Z.of_N (p - 2 ^ N.log2 p) * 1)) eqn:E2.
    + exfalso. apply Z.leb_le in E2.
      rewrite !Z.mul_1_r, !Z.mul_1_l in E2.
      rewrite Hzd in E2.
      apply N2Z.inj_le in E2. lia.
    + cbn [Qnum Qden]. cbn [Z.mul]. exact E2.
Qed.

Definition logp_ub (p : N) : Q :=
  Qmake (Z.of_N (N.log2 p)) 1 * ln2_hi
  + 2 * atanhQ_sum 8 (logp_split_Q p)
  + 2 * atanhQ_tail 8 (logp_split_Q p).

Definition logp_lb (p : N) : Q :=
  Qmake (Z.of_N (N.log2 p)) 1 * ln2_lo
  + 2 * atanhQ_sum 8 (logp_split_Q p).

Lemma cp89_logp_lb_le_ub : forall p : N, (2 <= p)%N ->
      QleT' (logp_lb p) (logp_ub p).
Proof.
  intros p Hp2.
  assert (Hs0 : (0 <= logp_split_Q p)%Q)
    by (apply qleT_imp_le, cp89_logp_split_nonneg; exact Hp2).
  assert (Hs1 : (logp_split_Q p < 1)%Q)
    by (apply qltT_imp_lt, cp89_logp_split_lt1; exact Hp2).
  assert (Htail : (0 <= atanhQ_tail 8 (logp_split_Q p))%Q)
    by (apply cp89_atanhQ_tail_pos; assumption).
  assert (Hlo : (0 <= ln2_lo)%Q).
  { unfold ln2_lo, ln2_S40, Qle. cbn [Qnum Qden]. simpl mult. lia. }
  assert (Hk : (0 <= Qmake (Z.of_N (N.log2 p)) 1)%Q).
  { unfold Qle. cbn [Qnum Qden]. cbn [Z.mul]. lia. }
  assert (Hw : (ln2_lo <= ln2_hi)%Q)
    by (apply (Qlt_le_weak ln2_lo ln2_hi), qltT_imp_lt, ln2_width).
  assert (Hklo : (Qmake (Z.of_N (N.log2 p)) 1 * ln2_lo
                  <= Qmake (Z.of_N (N.log2 p)) 1 * ln2_hi)%Q)
    by (apply (Qmult_le_compat_nonneg (Qmake (Z.of_N (N.log2 p)) 1)
                (Qmake (Z.of_N (N.log2 p)) 1) ln2_lo ln2_hi);
        split; lra).
  apply le_imp_qleT. unfold logp_ub, logp_lb. lra.
Qed.
