(* ===================================================================== *)
(* File        : cwb_rs_induct_leaf_crowns.v                             *)
(* Mission     : the two top faces of part 4 of cwb_rs_induct, roster    *)
(*               b2-46 and b2-47.  psi_upper_all composes the finite     *)
(*               window face and the factorial recurrence face into the  *)
(*               constant c0 upper bound of the certified psi prefix     *)
(*               carrier at every nat point from one on.  theorem_12     *)
(*               freezes the numeric certificate of the same bound at    *)
(*               the roster points 600, 25600, 500000 and 600000, the    *)
(*               window enclosures riding the certified prefix and       *)
(*               accumulator carriers, every order decision closing on   *)
(*               exact rationals by the kernel.                          *)
(* Dependencies: Stdlib PeanoNat, Lia, QArith.QArith, ZArith, Lqa; the    *)
(*               support module cwb_rs_induct (the carriers rsiQleT,      *)
(*               zzNatLeT, zzZEqT with their bridges, rsi_psi_ub); the    *)
(*               feeder leaves _leaf_prefix, _leaf_struct,               *)
(*               _leaf_analytic, _leaf_certs.                             *)
(* References  : donor RosserSchoenfeld/RS12/Proof.lean:15 with          *)
(*               PsiRecurrence.lean:34; RosserSchoenfeldPrime.lean:1021. *)
(* Constructivity: statement faces carried by Set; nat and Q carriers    *)
(*               only, exact rationals, no floats; no Coq.Reals import,  *)
(*               no classical import, no Axiom, Parameter, Admitted or   *)
(*               admit; every face closed at birth.                      *)
(* Build       : coqc -native-compiler no -q -Q <workdir> "" this file   *)
(*               for the analytic face gate; the same command with       *)
(*               -native-compiler yes for the numeric face gate.         *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct.
Require Import cwb_rs_induct_leaf_prefix.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_induct_leaf_analytic.
Require Import cwb_rs_induct_leaf_certs.

Open Scope Q_scope.

(* ==================== the windowed numeric enclosures ==================== *)

(* The strict margin enclosure at the certified prefix point 600: the
   certified prefix bracket 6919 * 693148 / 8000000 together with the
   exact margin 1 / 1000000 at the point scale stays below the donor
   constant c0 = 103883 / 100000.  The kernel decides the exact
   rational order at the fixed point. *)
Lemma rsic_pin600 :
  rsiQleT (rsi_QofZ 6919 * rsi_cQ + rsis_margin * rsi_QofN 600)
          (rsis_c0 * rsi_QofN 600).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* The strict margin enclosure at the certified block endpoint 25600. *)
Lemma rsic_pin25600 :
  rsiQleT (rsi_QofZ 296583 * rsi_cQ + rsis_margin * rsi_QofN 25600)
          (rsis_c0 * rsi_QofN 25600).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* The strict margin enclosure at the certified block endpoint 500000,
   at the certified unit-sum accumulator 5793100 of the hint march. *)
Lemma rsic_pin500000 :
  rsiQleT (rsi_QofZ 5793100 * rsi_cQ + rsis_margin * rsi_QofN 500000)
          (rsis_c0 * rsi_QofN 500000).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* ==================== face psi_upper_all, donor Proof.lean 15 ============ *)

(* Donor face: the constant c0 bound of the certified psi prefix
   carrier at every nat point from one on.  The donor proof composes
   the finite window certificate with the factorial recurrence under
   strong induction on the floor of the point.  The cast keeps the
   composition: the window face enters through the struct leaf
   psi_finite, whose strict margin reading passes to the ladder base
   after the nonnegative margin is absorbed; the recurrence face
   enters as the ladder step; the strong induction closes through the
   analytic leaf ladder. *)
Theorem psi_upper_all :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  (forall n : nat, zzNatLeT 500000 n ->
      rsiQleT (rsi_psi_ub n)
        ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q)) ->
  forall n : nat, zzNatLeT 1 n ->
      rsiQleT (rsi_psi_ub n) ((rsi_QofN n * rsil_c0)%Q).
Proof.
  intros Hwin Hstep.
  pose proof (psi_finite Hwin) as Hfin.
  assert (Hbase : forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
            rsiQleT (rsi_psi_ub m) ((rsi_QofN m * rsil_c0)%Q)).
  { intros m Hm1 Hm500.
    apply rsi_le_imp_qleT.
    pose proof (rsi_qleT_imp_le _ _ (Hfin m Hm1 Hm500)) as Hb.
    assert (Hpos : (0 <= rsis_margin * rsi_QofN m)%Q).
    { apply Qmult_le_0_compat.
      - unfold rsis_margin, Qle, Qnum, Qden. cbn. lia.
      - apply rsi_QofN_pos. }
    unfold rsis_margin, rsis_c0, rsil_c0 in *.
    lra. }
  intros n Hn1.
  exact (strong_induction_ladder_floor_y Hbase Hstep n Hn1).
Qed.

(* ==================== face theorem_12, donor line 1021 ================== *)

(* Donor face: psi x < c0 * x for every positive point, the top level
   reading of the donor theorem_12 whose proof is psi_upper_all.  The
   cast freezes the numeric certificate at the roster points: the
   strict c0 enclosure at the prefix point 600 rides the certified
   prefix carrier with the windowed pin lemma, and the enclosure at
   the block endpoint 25600 is the window face psi_finite read at
   that point through the leb decision channel; the enclosure at the
   block endpoint 500000 rides the certified unit-sum accumulator
   5793100 of the hint march with its pin; the first component
   instantiates psi_upper_all at the point 600000, where the strong
   induction fires the recurrence step on the descent point 10000. *)
Theorem theorem_12 :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  (forall n : nat, zzNatLeT 500000 n ->
      rsiQleT (rsi_psi_ub n)
        ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q)) ->
  prod
    (rsiQleT (rsi_psi_ub 600000) (rsi_QofN 600000 * rsil_c0))
    (prod
      (rsiQleT (rsi_psi_ub 600 + rsis_margin * rsi_QofN 600)
               (rsis_c0 * rsi_QofN 600))
      (prod
        (rsiQleT (rsi_psi_ub 25600 + rsis_margin * rsi_QofN 25600)
                 (rsis_c0 * rsi_QofN 25600))
        (prod
          (zzZEqT (rsi_unitSum 600 + cwb_sumHints cwb_hints_00
                   + cwb_sumHints cwb_hints_19) 5793100)
          (rsiQleT (rsi_QofZ 5793100 * rsi_cQ
                    + rsis_margin * rsi_QofN 500000)
                   (rsis_c0 * rsi_QofN 500000))))).
Proof.
  intros Hwin Hstep.
  pose proof (psi_upper_all Hwin Hstep) as Hall.
  split.
  - exact (Hall 600000%nat (rsil_zzNatLeT_of_le 1%nat 600000%nat
              (proj1 (Nat.leb_le 1%nat 600000%nat)
                     ltac:(vm_compute; reflexivity)))).
  - split.
    + apply rsi_le_imp_qleT.
      pose proof (rsi_qleT_imp_le _ _ psi_prefix_600) as H1.
      pose proof (rsi_qleT_imp_le _ _ rsic_pin600) as H2.
      apply (Qle_trans _ (rsi_QofZ 6919 * rsi_cQ
                          + rsis_margin * rsi_QofN 600)).
      * apply rsi_Qplus_le_compat. exact H1. apply Qle_refl.
      * exact H2.
    + split.
      * exact (psi_finite Hwin 25600%nat
                  (rsil_zzNatLeT_of_le 1%nat 25600%nat
                     (proj1 (Nat.leb_le 1%nat 25600%nat)
                            ltac:(vm_compute; reflexivity)))
                  (rsil_zzNatLeT_of_le 25600%nat 500000%nat
                     (proj1 (Nat.leb_le 25600%nat 500000%nat)
                            ltac:(vm_compute; reflexivity)))).
      * split.
        -- exact (fst (snd psi_certificate_19)).
        -- exact rsic_pin500000.
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions psi_upper_all.
Print Assumptions theorem_12.
