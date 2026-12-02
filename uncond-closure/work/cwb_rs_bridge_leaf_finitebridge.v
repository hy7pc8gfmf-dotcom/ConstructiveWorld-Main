(* ===================================================================== *)
(* File        : cwb_rs_bridge_leaf_finitebridge.v                       *)
(* Mission     : roster faces b2-56 and b2-59 of part 5, module          *)
(*               cwb_rs_bridge: the finite bridge family of the donor    *)
(*               Rosser Schoenfeld module RS12/FiniteBridge.lean lines   *)
(*               30 and 7, cast on the pure constructive surface.  Face  *)
(*               floor_div_sixty_lt recasts the donor recurrence step    *)
(*               floor(x/60) < floor(x) for 2 <= x: on the nat grain the *)
(*               floor reading is the Euclidean division by sixty, and   *)
(*               the proof is the division identity plus the order       *)
(*               arithmetic of the remainder.  Face                     *)
(*               psi_finite_of_integer_bounds recasts the donor bridge   *)
(*               from the certified finite integer interval to the       *)
(*               strict real constant bound: given a certified slope     *)
(*               face over the integer window (600, B], every point of   *)
(*               (0, B] carries the strict constant bound, the donor     *)
(*               strictness being carried by the exact rational margin   *)
(*               1/1000000 at the point scale.  The proof is the donor   *)
(*               proof: the case split at 600, the small branch          *)
(*               consuming the green small face of the small leaf, the   *)
(*               integer branch consuming the declared certified slope   *)
(*               antecedent.  The pinned instance at the certified       *)
(*               window 500000 consumes the green join face              *)
(*               psi_finite_integer of the struct leaf, in the declared   *)
(*               antecedent convention of the struct leaf itself.        *)
(* Dependencies: Stdlib List, PeanoNat, Lia, QArith.QArith, ZArith,      *)
(*               Lqa; cwb_rs_weighted (the strict nat order carrier),    *)
(*               cwb_rs_induct, the struct leaf, and the small leaf      *)
(*               cwb_rs_bridge_leaf_small.                               *)
(* References  : donor RosserSchoenfeld/RS12/FiniteBridge.lean lines 30  *)
(*               and 7.                                                  *)
(* Constructivity: statement faces carried by Set; exact rationals only, *)
(*               no floats; no Coq.Reals import, no classical import,    *)
(*               no Axiom, Parameter, Admitted or admit; every face      *)
(*               closed at birth.                                        *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> ""             *)
(*               cwb_rs_bridge_leaf_finitebridge.v.                      *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.
Require Import cwb_rs_induct.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_bridge_leaf_small.

Open Scope Q_scope.

(* ==================== face floor_div_sixty_lt, FiniteBridge 30 ======== *)

(* Donor face: the recurrence argument is strictly smaller for natural
   floor induction.  On the nat grain the floor of the sixtieth reads as
   the Euclidean quotient, and the strict drop holds from two on. *)
Theorem floor_div_sixty_lt : forall x : nat,
  zzNatLeT 2 x -> rsTnatLtT (x / 60) x.
Proof.
  intros x H2.
  apply rsTnatLtT_of_lt.
  pose proof (rsis_zzNatLeT_imp_le _ _ H2) as H2n.
  pose proof (Nat.div_mod x 60 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound x 60 ltac:(lia)) as Hmod.
  lia.
Qed.

(* ==================== face psi_finite_of_integer_bounds, FiniteBridge 7 *)

(* Donor face: convert a certified finite integer interval to the strict
   constant bound.  The strictness travels by the exact margin at the
   point scale; the small branch consumes the green small face. *)
Theorem psi_finite_of_integer_bounds :
  forall B : nat,
    (forall m : nat, zzNatLeT 601 m -> zzNatLeT m B ->
        rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
    forall m : nat, zzNatLeT 1 m -> zzNatLeT m B ->
      rsiQleT (rsi_psi_ub m + rsis_margin * rsi_QofN m)
              (rsis_c0 * rsi_QofN m)%Q.
Proof.
  intros B Hcert m H1 HB.
  destruct (Nat.leb 601 m) eqn:E.
  - pose proof (rsi_qleT_imp_le _ _
        (Hcert m
           (rsis_zzNatLeT_of_le 601 m (proj1 (Nat.leb_le 601 m) E))
           HB)) as Hb.
    apply rsi_le_imp_qleT.
    unfold rsis_c0, rsis_slope, rsis_margin in Hb |- *.
    lra.
  - apply Nat.leb_gt in E.
    pose proof (rsi_qleT_imp_le _ _
        (small m H1 (rsis_zzNatLeT_of_le m 600 ltac:(lia)))) as Hb.
    apply rsi_le_imp_qleT.
    unfold rsis_c0, rsis_slope, rsis_margin in Hb |- *.
    lra.
Qed.

(* The pinned instance at the certified window 500000: the certificate
   is the green join face psi_finite_integer of the struct leaf with its
   two declared half window antecedents, exactly the donor composition. *)
Theorem psi_finite_of_integer_bounds_500000 :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 250600 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  (forall m : nat, zzNatLeT 250601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_psi_ub m + rsis_margin * rsi_QofN m)
            (rsis_c0 * rsi_QofN m)%Q.
Proof.
  intros H1 H2.
  exact (psi_finite_of_integer_bounds 500000 (psi_finite_integer H1 H2)).
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions floor_div_sixty_lt.
Print Assumptions psi_finite_of_integer_bounds.
Print Assumptions psi_finite_of_integer_bounds_500000.
