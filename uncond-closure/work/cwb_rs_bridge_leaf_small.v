(* ===================================================================== *)
(* File        : cwb_rs_bridge_leaf_small.v                              *)
(* Mission     : roster faces b2-48 (checks600) and b2-49 (small) of     *)
(*               part 5, module cwb_rs_bridge: the small-window pair of  *)
(*               the donor Rosser Schoenfeld module RS12/Small.lean      *)
(*               lines 10 and 18, cast on the pure constructive surface  *)
(*               of the zero-axiom standard.  Face checks600 recasts the *)
(*               donor kernel decision checkAllPsiLeMulWith 600          *)
(*               (1038829/1000000) 20 = true: the sandbox kernel march   *)
(*               rsis_small_march 0 600 0 carries the same window and    *)
(*               the same slope coefficient, and the face is the         *)
(*               true-name bridge of the certified decision face         *)
(*               rsis_small_check.  Face small recasts the donor         *)
(*               statement: for every real point x with 0 < x <= 600,    *)
(*               psi x < 1.03883 x.  The point travels as the nat point  *)
(*               m of (0, 600], the psi prefix bound travels as the      *)
(*               certified carrier rsi_psi_ub, and the donor strictness  *)
(*               is carried by the exact rational margin 1/1000000 at    *)
(*               the point scale, so the face states psi_ub m plus       *)
(*               margin*m below c0*m, whose reading is psi m < c0*m at   *)
(*               every certified point.  The proof consumes the green    *)
(*               small window slope face psiSmall_slope and closes by    *)
(*               the exact rational identity c0 = slope + margin.        *)
(* Dependencies: Stdlib List, PeanoNat, Lia, QArith.QArith, ZArith,      *)
(*               Lqa; the support module cwb_rs_induct and the struct    *)
(*               leaf cwb_rs_induct_leaf_struct.                         *)
(* References  : donor RosserSchoenfeld/RS12/Small.lean lines 10 and 18. *)
(* Constructivity: statement faces carried by Set; exact rationals only, *)
(*               no floats; no Coq.Reals import, no classical import,    *)
(*               no Axiom, Parameter, Admitted or admit; every face      *)
(*               closed at birth.                                        *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> ""             *)
(*               cwb_rs_bridge_leaf_small.v.                             *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct.
Require Import cwb_rs_induct_leaf_struct.

Open Scope Q_scope.

(* ==================== face checks600, donor Small.lean 10 ============= *)

(* Donor face: the kernel decision that the fixed 600 input certificate
   checks every slope of the small block and the final accumulator at
   the scale 1038829/1000000.  The sandbox kernel march marches the
   points 1 through 600 with the scaled weight ceiling accumulator and
   the per point slope guard, and its acceptance is a bounded kernel
   decision, exactly the donor decide +kernel reading. *)
Theorem checks600 : zzBoolT (rsis_small_march 0 600 0).
Proof. exact rsis_small_check. Qed.

(* ==================== face small, donor Small.lean 18 ================= *)

(* Donor face: psi x < c0 x for every real x of (0, 600].  The nat
   grain of this cast states the certified prefix bound at the point m
   with the strictness carried by the exact margin: psi_ub m plus
   margin*m stays below c0*m, and since the margin is exact and the
   carrier bound is certified at every point, the reading psi m < c0*m
   holds at every point of the window. *)
Theorem small : forall m : nat,
  zzNatLeT 1 m -> zzNatLeT m 600 ->
  rsiQleT (rsi_psi_ub m + rsis_margin * rsi_QofN m)
          (rsis_c0 * rsi_QofN m)%Q.
Proof.
  intros m H1 H2.
  pose proof (rsi_qleT_imp_le _ _ (psiSmall_slope m H1 H2)) as Hb.
  apply rsi_le_imp_qleT.
  unfold rsis_c0, rsis_slope, rsis_margin in Hb |- *.
  lra.
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions checks600.
Print Assumptions small.
