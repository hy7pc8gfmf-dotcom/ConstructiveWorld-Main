(* ======================================================================= *)
(* File        : tlS_r3_wallis_pts.v
Purpose.  The three proven point faces of the Stirling hypothesis at
  the single point atanh edges of depth 30.  At each point the single
  point edges bracket the log factorial directly, so every comparison
  closes from the kit monotonicity faces, the certified bracket pins,
  and linear rational arithmetic over the pin literals.  The earlier
  sum-over-points edge family stays dropped.  Statements:
  tlR_hyp_stirling_h1, tlR_hyp_stirling_h2, tlR_hyp_stirling_h3.
Interface.  The three Lemmas above, consumed by the tail chain driver.
Dependencies.  Stdlib QArith.QArith, QArith.Qround, QArith.Qfield,
  ZArith, Psatz, Lqa; cwb_cp89_lnkit; tlS_r3_wallis_def;
  tlS_r3_wallis_w; tlS_r3_wallis_wpins; tlS_r3_wallis_wfaces.
Evidence.  Build form coqc -native-compiler no -q -Q <tailchain> ""
  -Q <zero-axiom-leaves> "" -Q <work> "" tlS_r3_wallis_pts.v answers
  RC 0, and Print Assumptions on each of the three faces answers
  Closed under the global context.
Exit-codes.  0 green build with zero assumption faces; nonzero build
  failure.
Proof chain.  At each point: Eo the factorial face at the floor point,
  then Ea, Es, Et the zero chain at the first point, then Ef the floor
  point face at the inject_Z k form that the wpins equality lemmas
  state verbatim, then split into two branches, each closed by
  qlt_imp_qltT and lra.  The transport that Eo and Ef certify runs as
  change, that is kernel conversion, because a Qeq hypothesis can only
  be rewritten through the ring morphisms of QArith and cannot reach
  under tlS_at.  The division 1 / (4 * inject_Z k) reduces to its
  literal by the same conversion.
## proof body
*)

From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Psatz Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.
Require Import tlS_r3_wallis_w.
Require Import tlS_r3_wallis_wpins.
Require Import tlS_r3_wallis_wfaces.

Open Scope Q_scope.

(* ==================== the order side conditions at each point ==================== *)

(* These come first because the six pin bridges below consume them. *)

Lemma tlR_at2_pos : (0 < tlS_at (inject_Z 2))%Q.
Proof. change (0 < (1 # 3))%Q. lra. Qed.

Lemma tlR_at2_qle0 : QleT' 0 (tlS_at (inject_Z 2)).
Proof. apply le_imp_qleT. apply Qlt_le_weak. exact tlR_at2_pos. Qed.

Lemma tlR_at2_qlt1 : QltT (tlS_at (inject_Z 2)) 1.
Proof. apply qlt_imp_qltT. change ((1 # 3) < 1)%Q. lra. Qed.

Lemma tlR_at2_le1 : (tlS_at (inject_Z 2) <= 1)%Q.
Proof. apply Qlt_le_weak. apply qltT_imp_lt. exact tlR_at2_qlt1. Qed.

Lemma tlR_at3_pos : (0 < tlS_at (inject_Z 3))%Q.
Proof. change (0 < (1 # 2))%Q. lra. Qed.

Lemma tlR_at3_qle0 : QleT' 0 (tlS_at (inject_Z 3)).
Proof. apply le_imp_qleT. apply Qlt_le_weak. exact tlR_at3_pos. Qed.

Lemma tlR_at3_qlt1 : QltT (tlS_at (inject_Z 3)) 1.
Proof. apply qlt_imp_qltT. change ((1 # 2) < 1)%Q. lra. Qed.

Lemma tlR_at3_le1 : (tlS_at (inject_Z 3) <= 1)%Q.
Proof. apply Qlt_le_weak. apply qltT_imp_lt. exact tlR_at3_qlt1. Qed.

Lemma tlR_at6_pos : (0 < tlS_at (inject_Z 6))%Q.
Proof. change (0 < (5 # 7))%Q. lra. Qed.

Lemma tlR_at6_qle0 : QleT' 0 (tlS_at (inject_Z 6)).
Proof. apply le_imp_qleT. apply Qlt_le_weak. exact tlR_at6_pos. Qed.

Lemma tlR_at6_qlt1 : QltT (tlS_at (inject_Z 6)) 1.
Proof. apply qlt_imp_qltT. change ((5 # 7) < 1)%Q. lra. Qed.

Lemma tlR_at6_le1 : (tlS_at (inject_Z 6) <= 1)%Q.
Proof. apply Qlt_le_weak. apply qltT_imp_lt. exact tlR_at6_qlt1. Qed.

(* ==================== the six pin bridges ==================== *)

(* Each bridge moves one pin literal from its depth 16 equality face in
   wpins to the depth 30 form the point faces state, through the kit
   monotonicity faces and the depth 14 increment. *)

(* The tight sum chain: d steps add at most d copies of the depth K tail.
   The kit upper chain carries one extra tail of slack so that its base
   case stays positive, and that slack would double count against the
   tail bound of the depth 30 face, so the bridges use this tight form. *)
Lemma tlR_pts_sum_tight :
  forall (t : Q) (K d : nat), QleT' 0 t -> QltT t 1 ->
    (atanhQ_sum (K + d) t
     <= atanhQ_sum K t + inject_Z (Z.of_nat d) * atanhQ_tail K t)%Q.
Proof.
  intros t K d H0 H1.
  pose proof (qleT_imp_le _ _ H0) as H0p.
  pose proof (qltT_imp_lt _ _ H1) as H1p.
  induction d as [|d IH].
  - rewrite Nat.add_0_r.
    assert (E0 : (inject_Z (Z.of_nat 0) == 0)%Q) by reflexivity.
    rewrite E0. lra.
  - replace (K + S d)%nat with (S (K + d))%nat by lia.
    pose proof (qleT_imp_le _ _ (ln_atanh_upper t (K + d) H0 H1)) as Hstep.
    pose proof (tlR_atanhQ_tail_dec t K d H0p H1p) as Htd.
    assert (Hz : Z.of_nat (S d) = (Z.of_nat d + 1)%Z) by apply Nat2Z.inj_succ.
    assert (Ed : (inject_Z (Z.of_nat (S d)) == inject_Z (Z.of_nat d) + 1)%Q).
    { rewrite Hz. rewrite inject_Z_plus.
      assert (E1 : (inject_Z 1 == 1)%Q) by reflexivity.
      rewrite E1. reflexivity. }
    rewrite Ed.
    assert (Edist : ((inject_Z (Z.of_nat d) + 1) * atanhQ_tail K t
                     == inject_Z (Z.of_nat d) * atanhQ_tail K t
                        + atanhQ_tail K t)%Q) by ring.
    rewrite Edist.
    apply Qle_trans with (atanhQ_sum (K + d) t + atanhQ_tail (K + d) t).
    + exact Hstep.
    + apply Qle_trans with (atanhQ_sum (K + d) t + atanhQ_tail K t).
      * apply Qplus_le_compat; [apply Qle_refl | exact Htd].
      * apply Qle_trans with
          ((atanhQ_sum K t + inject_Z (Z.of_nat d) * atanhQ_tail K t)
           + atanhQ_tail K t).
        -- apply Qplus_le_compat; [exact IH | apply Qle_refl].
        -- rewrite Qplus_assoc. apply Qle_refl.
Qed.

Lemma tlR_lo2_lit_le : (tlR_lo2_lit
  <= 2 * atanhQ_sum 30 (tlS_at (inject_Z 2)))%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_lo2_lit_eq) as E.
  pose proof (qleT_imp_le _ _
               (cp89_atanhQ_mono (tlS_at (inject_Z 2)) 16 14
                 (Qlt_le_weak 0 (tlS_at (inject_Z 2))
                   tlR_at2_pos))) as Hm.
  replace (16 + 14)%nat with 30%nat in Hm by lia.
  rewrite E. lra.
Qed.

Lemma tlR_hi2_lit_ge : (2 * (atanhQ_sum 30 (tlS_at (inject_Z 2))
                             + atanhQ_tail 30 (tlS_at (inject_Z 2)))
                         <= tlR_hi2_lit)%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_hi2_lit_eq) as E.
  pose proof (tlR_pts_sum_tight (tlS_at (inject_Z 2)) 16 14
                tlR_at2_qle0 tlR_at2_qlt1) as Hs.
  replace (inject_Z (Z.of_nat 14)) with 14%Q in Hs by reflexivity.
  replace (16 + 14)%nat with 30%nat in Hs by lia.
  pose proof (tlR_atanhQ_tail_dec (tlS_at (inject_Z 2)) 16 14
                (qleT_imp_le _ _ tlR_at2_qle0)
                (qltT_imp_lt _ _ tlR_at2_qlt1)) as Ht.
  replace (16 + 14)%nat with 30%nat in Ht by lia.
  rewrite E. lra.
Qed.

Lemma tlR_lo3_lit_le : (tlR_lo3_lit
  <= 2 * atanhQ_sum 30 (tlS_at (inject_Z 3)))%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_lo3_lit_eq) as E.
  pose proof (qleT_imp_le _ _
               (cp89_atanhQ_mono (tlS_at (inject_Z 3)) 16 14
                 (Qlt_le_weak 0 (tlS_at (inject_Z 3))
                   tlR_at3_pos))) as Hm.
  replace (16 + 14)%nat with 30%nat in Hm by lia.
  rewrite E. lra.
Qed.

Lemma tlR_hi3_lit_ge : (2 * (atanhQ_sum 30 (tlS_at (inject_Z 3))
                             + atanhQ_tail 30 (tlS_at (inject_Z 3)))
                         <= tlR_hi3_lit)%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_hi3_lit_eq) as E.
  pose proof (tlR_pts_sum_tight (tlS_at (inject_Z 3)) 16 14
                tlR_at3_qle0 tlR_at3_qlt1) as Hs.
  replace (inject_Z (Z.of_nat 14)) with 14%Q in Hs by reflexivity.
  replace (16 + 14)%nat with 30%nat in Hs by lia.
  pose proof (tlR_atanhQ_tail_dec (tlS_at (inject_Z 3)) 16 14
                (qleT_imp_le _ _ tlR_at3_qle0)
                (qltT_imp_lt _ _ tlR_at3_qlt1)) as Ht.
  replace (16 + 14)%nat with 30%nat in Ht by lia.
  rewrite E. lra.
Qed.

Lemma tlR_lo6_lit_le : (tlR_lo6_lit
  <= 2 * atanhQ_sum 30 (tlS_at (inject_Z 6)))%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_lo6_lit_eq) as E.
  pose proof (qleT_imp_le _ _
               (cp89_atanhQ_mono (tlS_at (inject_Z 6)) 16 14
                 (Qlt_le_weak 0 (tlS_at (inject_Z 6))
                   tlR_at6_pos))) as Hm.
  replace (16 + 14)%nat with 30%nat in Hm by lia.
  rewrite E. lra.
Qed.

Lemma tlR_hi6_lit_ge : (2 * (atanhQ_sum 30 (tlS_at (inject_Z 6))
                             + atanhQ_tail 30 (tlS_at (inject_Z 6)))
                         <= tlR_hi6_lit)%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ tlR_hi6_lit_eq) as E.
  pose proof (tlR_pts_sum_tight (tlS_at (inject_Z 6)) 16 14
                tlR_at6_qle0 tlR_at6_qlt1) as Hs.
  replace (inject_Z (Z.of_nat 14)) with 14%Q in Hs by reflexivity.
  replace (16 + 14)%nat with 30%nat in Hs by lia.
  pose proof (tlR_atanhQ_tail_dec (tlS_at (inject_Z 6)) 16 14
                (qleT_imp_le _ _ tlR_at6_qle0)
                (qltT_imp_lt _ _ tlR_at6_qlt1)) as Ht.
  replace (16 + 14)%nat with 30%nat in Ht by lia.
  rewrite E. lra.
Qed.

(* ==================== the two edge pin bridges ==================== *)

Lemma tlR_w_lo_lit : QltT tlR_L_lit tlR_w_lo.
Proof.
  pose proof (qltT_imp_lt _ _ tlR_w_lo_lower) as H.
  pose proof (qeqT_imp_qeq _ _ tlR_L_lit_eq) as E.
  rewrite <- E in H.
  apply qlt_imp_qltT. exact H.
Qed.

Lemma tlR_w_hi_lit : QltT tlR_w_hi tlR_U_lit.
Proof.
  pose proof (qltT_imp_lt _ _ tlR_w_hi_upper) as H.
  pose proof (qeqT_imp_qeq _ _ tlR_U_lit_eq) as E.
  rewrite <- E in H.
  apply qlt_imp_qltT. exact H.
Qed.

(* ==================== the three point faces ==================== *)

(* The lower face value at the zero point stays above the lower edge. *)
Lemma tlR_hyp_stirling_h1 :
  tlS_hyp_stirling (tlS_lb 30) (tlS_ub 30) tlR_w_lo tlR_w_hi (3 # 2).
Proof.
  unfold tlS_hyp_stirling, tlS_fl, tlS_fact, tlS_factN, tlS_main_hi, tlS_main_lo.
  (* Eo : the factorial face at the floor point. *)
  assert (Eo : (tlS_factN (Z.to_nat (Qfloor (3 # 2)))
                == inject_Z (Qfloor (3 # 2)))%Q) by reflexivity.
  (* Ea, Es, Et : the zero chain, all closed by kernel computation. *)
  assert (Ea : (tlS_at (inject_Z 1) == 0)%Q) by (vm_compute; reflexivity).
  assert (Es : (atanhQ_sum 30 (tlS_at (inject_Z 1)) == 0)%Q)
    by (vm_compute; reflexivity).
  assert (Et : (atanhQ_tail 30 (tlS_at (inject_Z 1)) == 0)%Q)
    by (vm_compute; reflexivity).
  (* Ef : the floor point face at the inject_Z 1 form. *)
  assert (Ef : (inject_Z (Qfloor (3 # 2)) == inject_Z 1)%Q) by reflexivity.
  pose proof (qltT_imp_lt _ _ tlR_w_lo_lit) as HLo.
  pose proof (qltT_imp_lt _ _ tlR_w_hi_lit) as HU.
  unfold tlR_L_lit, tlR_U_lit in HLo, HU.
  split.
  - apply qlt_imp_qltT.
    change (0 < 2 * atanhQ_sum 30 (tlS_at (inject_Z 1))
            - ((1 + (1 # 2))
               * (2 * (atanhQ_sum 30 (tlS_at (inject_Z 1))
                       + atanhQ_tail 30 (tlS_at (inject_Z 1))))
               - 1 + (1 # 2) * tlR_w_hi))%Q.
    rewrite Es, Et.
    lra.
  - apply qlt_imp_qltT.
    change (2 * (atanhQ_sum 30 (tlS_at (inject_Z 1))
                 + atanhQ_tail 30 (tlS_at (inject_Z 1)))
            - ((1 + (1 # 2)) * (2 * atanhQ_sum 30 (tlS_at (inject_Z 1)))
               - 1 + (1 # 2) * tlR_w_lo)
            < (1 # 4))%Q.
    rewrite Es, Et.
    lra.
Qed.

(* The face value at the point t = 2 stays inside the pin bracket. *)
Lemma tlR_hyp_stirling_h2 :
  tlS_hyp_stirling (tlS_lb 30) (tlS_ub 30) tlR_w_lo tlR_w_hi (5 # 2).
Proof.
  unfold tlS_hyp_stirling, tlS_fl, tlS_fact, tlS_factN, tlS_main_hi, tlS_main_lo.
  (* Eo : the factorial face at the floor point. *)
  assert (Eo : (tlS_factN (Z.to_nat (Qfloor (5 # 2)))
                == inject_Z (Qfloor (5 # 2)))%Q) by reflexivity.
  (* Ef : the floor point face at the inject_Z 2 form of the wpins. *)
  assert (Ef : (inject_Z (Qfloor (5 # 2)) == inject_Z 2)%Q) by reflexivity.
  pose proof (qltT_imp_lt _ _ tlR_w_lo_lit) as HLo.
  pose proof (qltT_imp_lt _ _ tlR_w_hi_lit) as HU.
  unfold tlR_L_lit, tlR_U_lit in HLo, HU.
  pose proof tlR_lo2_lit_le as HA.
  pose proof tlR_hi2_lit_ge as HB.
  unfold tlR_lo2_lit, tlR_hi2_lit in HA, HB.
  split.
  - apply qlt_imp_qltT.
    change (0 < 2 * atanhQ_sum 30 (tlS_at (inject_Z 2))
            - ((2 + (1 # 2))
               * (2 * (atanhQ_sum 30 (tlS_at (inject_Z 2))
                       + atanhQ_tail 30 (tlS_at (inject_Z 2))))
               - 2 + (1 # 2) * tlR_w_hi))%Q.
    lra.
  - apply qlt_imp_qltT.
    change (2 * (atanhQ_sum 30 (tlS_at (inject_Z 2))
                 + atanhQ_tail 30 (tlS_at (inject_Z 2)))
            - ((2 + (1 # 2)) * (2 * atanhQ_sum 30 (tlS_at (inject_Z 2)))
               - 2 + (1 # 2) * tlR_w_lo)
            < (1 # 8))%Q.
    lra.
Qed.

(* The face value at the point t = 3 and its factorial 6 stays inside
   the pin brackets of both points. *)
Lemma tlR_hyp_stirling_h3 :
  tlS_hyp_stirling (tlS_lb 30) (tlS_ub 30) tlR_w_lo tlR_w_hi (7 # 2).
Proof.
  unfold tlS_hyp_stirling, tlS_fl, tlS_fact, tlS_factN, tlS_main_hi, tlS_main_lo.
  (* Eo : the factorial face at the floor point, 3! = 6. *)
  assert (Eo : (tlS_factN (Z.to_nat (Qfloor (7 # 2)))
                == inject_Z 6)%Q) by reflexivity.
  (* Ef : the floor point face at the inject_Z 3 form of the wpins. *)
  assert (Ef : (inject_Z (Qfloor (7 # 2)) == inject_Z 3)%Q) by reflexivity.
  pose proof (qltT_imp_lt _ _ tlR_w_lo_lit) as HLo.
  pose proof (qltT_imp_lt _ _ tlR_w_hi_lit) as HU.
  unfold tlR_L_lit, tlR_U_lit in HLo, HU.
  pose proof tlR_lo6_lit_le as HA6.
  pose proof tlR_hi6_lit_ge as HB6.
  pose proof tlR_lo3_lit_le as HA3.
  pose proof tlR_hi3_lit_ge as HB3.
  unfold tlR_lo6_lit, tlR_hi6_lit in HA6, HB6.
  unfold tlR_lo3_lit, tlR_hi3_lit in HA3, HB3.
  split.
  - apply qlt_imp_qltT.
    change (0 < 2 * atanhQ_sum 30 (tlS_at (inject_Z 6))
            - ((3 + (1 # 2))
               * (2 * (atanhQ_sum 30 (tlS_at (inject_Z 3))
                       + atanhQ_tail 30 (tlS_at (inject_Z 3))))
               - 3 + (1 # 2) * tlR_w_hi))%Q.
    lra.
  - apply qlt_imp_qltT.
    change (2 * (atanhQ_sum 30 (tlS_at (inject_Z 6))
                 + atanhQ_tail 30 (tlS_at (inject_Z 6)))
            - ((3 + (1 # 2)) * (2 * atanhQ_sum 30 (tlS_at (inject_Z 3)))
               - 3 + (1 # 2) * tlR_w_lo)
            < (1 # 12))%Q.
    lra.
Qed.
