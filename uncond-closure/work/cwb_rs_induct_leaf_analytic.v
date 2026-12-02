(* ===================================================================== *)
(* File        : cwb_rs_induct_leaf_analytic.v                           *)
(* Mission     : the analytic faces b2-43, b2-44 and b2-45 of part 4 of  *)
(*               cwb_rs_induct, translated from the donor proof          *)
(*               psi_upper_all (RosserSchoenfeld/RS12/Proof.lean): the   *)
(*               strong induction face composes the window bound and the *)
(*               step bound into the slope c0 bound at every nat point   *)
(*               from one on (line 18); the descent face gives the       *)
(*               strict point bound of the sixtieth (line 26); the       *)
(*               numeric face certifies the exact rational enclosure     *)
(*               1021 / 1000 + c0 / 60 + 3097 / 6000000 <= c0 with       *)
(*               c0 = 103883 / 100000 (line 30).                         *)
(* Dependencies: Stdlib QArith.QArith PeanoNat ZArith Lia Lqa, and the   *)
(*               groundwork module cwb_rs_induct of the same directory   *)
(*               (the Set carriers zzNatLeT and rsiQleT with bridges,    *)
(*               rsi_QofN and rsi_psi_ub with order faces).  No          *)
(*               Coq.Reals import, no classical imports, no Axiom,       *)
(*               Parameter, Admitted or admit; every face closed at      *)
(*               birth.                                                  *)
(* References  : RS12/Proof.lean:18, :26, :30; RS12/FiniteBridge.lean:30 *)
(*               (floor_div_sixty_lt); RS12/PsiRecurrence.lean:34        *)
(*               (slope 1.021); RosserSchoenfeldPrime_tables.lean:14     *)
(*               (c0 = 1.03883).                                         *)
(* Constructivity: statement faces carried by Set; nat and Q carriers    *)
(*               only, exact rationals, no floats; the numeric order     *)
(*               decision closes by vm_compute on exact rationals under  *)
(*               the bytecode machine.                                   *)
(* Build       : coqc -native-compiler yes -q -Q <workdir> ""            *)
(*               cwb_rs_induct_leaf_analytic.v                           *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith PeanoNat ZArith Lia Lqa.

Require Import cwb_rs_induct.

(* ==================== the donor constants ==================== *)

(* The donor constant c0 of RosserSchoenfeldPrime_tables.lean line 14
   and the donor recurrence slope of PsiRecurrence.lean line 34. *)
Definition rsil_c0 : Q := Qmake 103883 100000.
Definition rsil_slope1021 : Q := Qmake 1021 1000.

(* The exact margin of the numeric closure: the difference between c0
   and the slope pair sum 1021 / 1000 + c0 / 60.  Its positivity turns
   the numeric face below into the strict reading of the roster name. *)
Definition rsil_margin : Q := Qmake 3097 6000000.

(* ==================== the carrier bridges ==================== *)

(* The nat order carrier zzNatLeT reads as the nat order, and the nat
   order reads back into the carrier. *)
Lemma rsil_zzNatLeT_imp_le : forall a b : nat, zzNatLeT a b -> (a <= b)%nat.
Proof.
  intros a b H. unfold zzNatLeT in H.
  destruct (Nat.leb a b) eqn:E.
  - exact (proj1 (Nat.leb_le a b) E).
  - destruct H.
Qed.

Lemma rsil_zzNatLeT_of_le : forall a b : nat, (a <= b)%nat -> zzNatLeT a b.
Proof.
  intros a b H. unfold zzNatLeT.
  rewrite (proj2 (Nat.leb_le a b) H). exact tt.
Qed.

(* ==================== the rational image bridges ==================== *)

(* The rational image rsi_QofN is monotone in its point. *)
Lemma rsil_QofN_mono : forall a b : nat, (a <= b)%nat ->
  (rsi_QofN a <= rsi_QofN b)%Q.
Proof.
  intros a b H. unfold rsi_QofN, Qle, Qnum, Qden. cbn.
  rewrite !Z.mul_1_r. apply Nat2Z.inj_le. exact H.
Qed.

(* Sixty times the rational image equals the image of the sixty fold.
   The sixty fold is injected through Nat2Z.inj_mul before any
   reduction, so the point atom Z.of_nat (60 * j) never unfolds into a
   numeral fold of additions. *)
Lemma rsil_QofN_scale60 : forall j : nat,
  (60 * rsi_QofN j == rsi_QofN (60 * j))%Q.
Proof.
  intros j. unfold rsi_QofN. cbn [rsi_QofN].
  rewrite Nat2Z.inj_mul. cbn [Z.of_nat Qmult Pos.mul].
  reflexivity.
Qed.

(* Sixty times the image of the sixtieth stays under the image of the
   point: the sixtyfold point equals the sixtyfold sixtieth plus the
   remainder, and the remainder stays below sixty. *)
Lemma rsil_scale_60 : forall k : nat,
  (60 * rsi_QofN (k / 60) <= rsi_QofN k)%Q.
Proof.
  intros k.
  apply (Qle_trans _ (rsi_QofN (60 * (k / 60))%nat)).
  - apply rsi_qeq_imp_le. exact (rsil_QofN_scale60 (k / 60)%nat).
  - pose proof (Nat.div_mod_eq k 60) as Hd.
    pose proof (Nat.mod_upper_bound k 60 ltac:(lia)) as Hm.
    apply rsil_QofN_mono. lia.
Qed.

(* ==================== the descent face ==================== *)

(* The donor descent step floor_div_sixty_lt of FiniteBridge.lean line
   30, read at the nat point grain: the sixtieth of a point from two on
   is a strictly smaller point. *)
Theorem descent_floor_div_sixty :
  forall n : nat, zzNatLeT 2 n -> zzNatLeT (S (n / 60)) n.
Proof.
  intros n Hn.
  pose proof (rsil_zzNatLeT_imp_le 2 n Hn) as Htwo.
  pose proof (Nat.div_mod_eq n 60) as Hd.
  pose proof (Nat.mod_upper_bound n 60 ltac:(lia)) as Hm.
  assert (Hle : (S (n / 60) <= n)%nat) by lia.
  exact (rsil_zzNatLeT_of_le (S (n / 60)) n Hle).
Qed.

(* ==================== the numeric closure face ==================== *)

(* The numeric content of the donor closing step at Proof.lean line 30:
   the slope pair sum stays strictly below the donor constant c0.  The
   face carries the certified rational enclosure with the exact positive
   margin, and the order decision is kernel-checked on the exact
   rationals under the bytecode machine. *)
Theorem numeric_closure_1_021_plus_c0_over_60_lt_c0 :
  rsiQleT ((rsil_slope1021 + rsil_c0 / 60 + rsil_margin)%Q) rsil_c0.
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* ==================== the certified constant relations ==================== *)

(* The constant relations of the composition below, each a certified
   rational enclosure closed by vm_compute under the bytecode machine.
   The folded constant 103883 / 6000000 equals c0 / 60 exactly, so the
   composition never touches a division. *)
Lemma rsil_sum_le_cert :
  rsiQleT ((Qmake 1021 1000 + Qmake 103883 6000000)%Q) rsil_c0.
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

Lemma rsil_c0_le_60K_cert :
  rsiQleT (rsil_c0) ((60 * Qmake 103883 6000000)%Q).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* ==================== the order composition bridges ==================== *)

(* The descent share: sixty times the descent point image dominating the
   point image bounds the descent share of c0 by the point share of the
   folded constant. *)
Lemma rsil_share_le :
  forall y x : Q, (60 * y <= x)%Q -> (0 <= y)%Q ->
  (y * rsil_c0 <= x * Qmake 103883 6000000)%Q.
Proof.
  intros y x Hsc Hy.
  pose proof (rsi_qleT_imp_le _ _ rsil_c0_le_60K_cert) as Hub.
  assert (Hk0 : (0 <= Qmake 103883 6000000)%Q).
  { unfold Qle, Qnum, Qden. cbn. lia. }
  assert (H1 : (y * rsil_c0 <= y * (60 * Qmake 103883 6000000))%Q).
  { rewrite (Qmult_comm y rsil_c0),
      (Qmult_comm y (60 * Qmake 103883 6000000)).
    apply (Qmult_le_compat_r rsil_c0 (60 * Qmake 103883 6000000) y Hub Hy). }
  assert (E1 : (y * (60 * Qmake 103883 6000000)
                == (60 * y) * Qmake 103883 6000000)%Q).
  { rewrite (Qmult_assoc y 60 (Qmake 103883 6000000)), (Qmult_comm y 60).
    reflexivity. }
  rewrite E1 in H1.
  assert (H2 : ((60 * y) * Qmake 103883 6000000
                <= x * Qmake 103883 6000000)%Q).
  { apply (Qmult_le_compat_r (60 * y) x (Qmake 103883 6000000) Hsc Hk0). }
  apply (Qle_trans _ ((60 * y) * Qmake 103883 6000000)).
  - exact H1.
  - exact H2.
Qed.

(* The composition: the window step and the descent share fold into the
   scaled slope pair sum, and the certified sum bound carries it under
   the scaled c0. *)
Lemma rsil_assemble :
  forall pn p60 x y : Q,
  (pn <= x * Qmake 1021 1000 + p60)%Q ->
  (p60 <= y * rsil_c0)%Q ->
  (y * rsil_c0 <= x * Qmake 103883 6000000)%Q ->
  ((Qmake 1021 1000 + Qmake 103883 6000000) * x <= rsil_c0 * x)%Q ->
  (pn <= x * rsil_c0)%Q.
Proof.
  intros pn p60 x y H1 H2 H3 H4.
  apply (Qle_trans _ (x * Qmake 1021 1000 + p60)).
  - exact H1.
  - apply (Qle_trans _ (x * Qmake 1021 1000 + x * Qmake 103883 6000000)).
    + apply (rsi_Qplus_le_compat (x * Qmake 1021 1000)
               (x * Qmake 1021 1000) p60 (x * Qmake 103883 6000000)
               (Qle_refl _)
               (Qle_trans p60 (y * rsil_c0)
                  (x * Qmake 103883 6000000) H2 H3)).
    + apply (Qle_trans _ (x * (Qmake 1021 1000 + Qmake 103883 6000000))).
      * rewrite (Qmult_comm x (Qmake 1021 1000 + Qmake 103883 6000000)).
        rewrite (Qmult_plus_distr_l (Qmake 1021 1000)
                   (Qmake 103883 6000000) x).
        rewrite (Qmult_comm (Qmake 1021 1000) x).
        rewrite (Qmult_comm (Qmake 103883 6000000) x).
        apply Qle_refl.
      * rewrite (Qmult_comm x (Qmake 1021 1000 + Qmake 103883 6000000)).
        rewrite (Qmult_comm x rsil_c0).
        exact H4.
Qed.

(* ==================== the strong induction face ==================== *)

(* The induction runs on a natural number measure: the measure of the
   point bounds the point, and the measure of the descent point is
   smaller along the descent, so the induction hypothesis covers the
   descent point.  The order chain composes the certified constant
   relations with explicit rational order lemmas, so no arithmetic
   solver rides the composition. *)
Lemma rsil_ladder_measure :
  forall (base : forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
                 rsiQleT (rsi_psi_ub m) ((rsi_QofN m * rsil_c0)%Q))
         (step : forall n : nat, zzNatLeT 500000 n ->
                 rsiQleT (rsi_psi_ub n)
                    ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q))
         (measure : nat),
  forall n : nat, zzNatLeT n measure -> zzNatLeT 1 n ->
  rsiQleT (rsi_psi_ub n) ((rsi_QofN n * rsil_c0)%Q).
Proof.
  intros base step measure.
  induction measure as [| m IH]; intros n Hm Hone.
  - pose proof (rsil_zzNatLeT_imp_le n 0%nat Hm) as Hm0.
    pose proof (rsil_zzNatLeT_imp_le 1 n Hone) as Hn1. lia.
  - destruct (Nat.leb n 500000) eqn:E.
    + exact (base n Hone
               (rsil_zzNatLeT_of_le n 500000 (proj1 (Nat.leb_le n 500000) E))).
    + pose proof (proj1 (Nat.leb_gt n 500000) E) as Hnbig.
      pose proof (Nat.lt_le_incl _ _ Hnbig) as Hge500.
      pose proof (proj1 (Nat.leb_le 2 500000) eq_refl) as H2k.
      pose proof (proj1 (Nat.leb_le 60 500000) eq_refl) as H60k.
      assert (Hz2 : zzNatLeT 2 n)
        by exact (rsil_zzNatLeT_of_le 2 n
                    (Nat.le_trans 2 500000 n H2k Hge500)).
      pose proof (rsil_zzNatLeT_imp_le 2 n Hz2) as Hge2.
      pose proof (rsil_zzNatLeT_imp_le _ _
        (descent_floor_div_sixty n Hz2)) as Hless.
      pose proof (Nat.div_mod_eq n 60) as Hd.
      pose proof (Nat.mod_upper_bound n 60 ltac:(lia)) as Hmod.
      pose proof (rsil_zzNatLeT_imp_le n (S m) Hm) as Hnm.
      assert (Hd1 : (1 <= n / 60)%nat) by lia.
      assert (Hdm : (n / 60 <= m)%nat) by lia.
      specialize (IH (n / 60)%nat (rsil_zzNatLeT_of_le _ _ Hdm)
                     (rsil_zzNatLeT_of_le 1 _ Hd1)).
      pose proof (step n (rsil_zzNatLeT_of_le 500000 n Hge500)) as Hst.
      apply rsi_le_imp_qleT.
      pose proof (rsil_scale_60 n) as Hsc.
      pose proof (rsi_QofN_pos (n / 60)%nat) as Hypos.
      pose proof (rsi_QofN_pos n) as Hxpos.
      pose proof (rsil_share_le (rsi_QofN (n / 60)) (rsi_QofN n)
                    Hsc Hypos) as Hshare.
      assert (Hsum : ((Qmake 1021 1000 + Qmake 103883 6000000)
                      * rsi_QofN n <= rsil_c0 * rsi_QofN n)%Q).
      { apply (Qmult_le_compat_r (Qmake 1021 1000 + Qmake 103883 6000000)
                 rsil_c0 (rsi_QofN n)
                 (rsi_qleT_imp_le _ _ rsil_sum_le_cert) Hxpos). }
      pose proof (rsi_qleT_imp_le _ _ IH) as Hih.
      pose proof (rsi_qleT_imp_le _ _ Hst) as Hstp.
      exact (rsil_assemble (rsi_psi_ub n) (rsi_psi_ub (n / 60))
               (rsi_QofN n) (rsi_QofN (n / 60)) Hstp Hih Hshare Hsum).
Qed.

(* The strong induction face, the donor induction block of Proof.lean
   line 18: the window bound and the step bound compose into the slope
   c0 bound at every nat point from one on. *)
Theorem strong_induction_ladder_floor_y :
  forall (base : forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
                 rsiQleT (rsi_psi_ub m) ((rsi_QofN m * rsil_c0)%Q))
         (step : forall n : nat, zzNatLeT 500000 n ->
                 rsiQleT (rsi_psi_ub n)
                    ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q)),
  forall n : nat, zzNatLeT 1 n ->
  rsiQleT (rsi_psi_ub n) ((rsi_QofN n * rsil_c0)%Q).
Proof.
  intros base step n Hone.
  exact (rsil_ladder_measure base step n n
           (rsil_zzNatLeT_of_le n n (Nat.le_refl n)) Hone).
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions strong_induction_ladder_floor_y.
Print Assumptions descent_floor_div_sixty.
Print Assumptions numeric_closure_1_021_plus_c0_over_60_lt_c0.
