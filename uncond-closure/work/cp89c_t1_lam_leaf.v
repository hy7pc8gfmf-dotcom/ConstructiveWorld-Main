(* ===================================================================== *)
(* File name: cp89c_t1_lam_leaf                                         *)
(* Mission: the lambda-order face tlT_hyp_lam for the constant pair of   *)
(*   the CP89 corollary route on the concrete record cp89c_t1_D, plus    *)
(*   the pinned identity content of the two data constants (2.30)/(2.31) *)
(*   and their certified window.  With the constant cert lambda pair the *)
(*   data constants ARE the right sides of (2.30)/(2.31) evaluated at    *)
(*   the cert pair:                                                      *)
(*     tlT_L_plus D  == tlC_fixed_plus (omega+) (sums)                   *)
(*                                        Lplus_cert Lminus_cert         *)
(*   and the twin equation for tlT_L_minus, both closed by computation   *)
(*   (the tlT-side reading of the corollary route; the self-justified    *)
(*   pair of the route is (tlC_Lm, tlC_Lp) per tlC_L_formulas).  The     *)
(*   cert pair of leaf_constants brackets the data constants on both     *)
(*   sides:                                                              *)
(*     tlC_Lp <= tlT_L_plus D <= Lplus_cert,                             *)
(*     Lminus_cert <= tlT_L_minus D <= tlC_Lm,                           *)
(*   and the (2.41) endpoints close on the data constants directly:      *)
(*     25/26 < tlT_L_minus D  and  tlT_L_plus D < 27/26.                 *)
(*   Registration note (honest deviation): the survey line tlT_L_plus/   *)
(*   minus(D_cp89) = tlC_Lp/Lm as an EQUALITY pin is false on this   *)
(*   instance -- exact rational computation gives                       *)
(*   tlT_L_plus D = 1.038383497888... vs tlC_Lp = 1.038383497858...      *)
(*   (the cert pair is a 4.15e-11-class safe rounding of the exact       *)
(*   (2.37) constants), so the pin is cast here in its true form: the    *)
(*   self-justified-pair identity plus the certified window orderings.   *)
(* Statement inventory: Lemma cp89c_t1_hyp_lam, cp89c_t1_L_plus_fixed,   *)
(*   cp89c_t1_L_minus_fixed, cp89c_t1_Lp_le_LplusD,                      *)
(*   cp89c_t1_LplusD_le_cert, cp89c_t1_Lminus_le_LminusD,                *)
(*   cp89c_t1_LminusD_le_Lm, cp89c_t1_c41l_lt_LminusD,                   *)
(*   cp89c_t1_LplusD_lt_c41u.                                            *)
(* Dependencies: Stdlib QArith List; cwb_cp89_lnkit (Id, id_refl,        *)
(*   qleT_of); tlT_theorem2 (tlT_hyp_lam, tlT_L_plus, tlT_L_minus,       *)
(*   QltT', QleT'); cp89c_t1_data_leaf (the record); tlC_corollary1      *)
(*   (tlC_fixed_plus, tlC_fixed_minus, tlC_Lp, tlC_Lm, the six sums);    *)
(*   leaf_constants (Lplus_cert, Lminus_cert, c41l, c41u).  No Reals,    *)
(*   no classical import, no assumption command.                         *)
(* Build form: coqc -native-compiler no -q                              *)
(*   -Q D:/ComplexAnalysis/attn/r1-cast-20261120/tailchain-20261125 ""   *)
(*   -Q D:/ComplexAnalysis/attn/confluence-base-20261125/zero-axiom-leaves "" *)
(*   -Q D:/ComplexAnalysis/attn/r1-cast-20261120/work ""                *)
(*   D:/ComplexAnalysis/attn/r1-cast-20261120/work/cp89c_t1_lam_leaf.v  *)
(* ===================================================================== *)

From Stdlib Require Import QArith List.
Require Import cwb_cp89_lnkit.
Require Import tlT_theorem2.
Require Import cp89c_t1_data_leaf.
Require Import tlC_corollary1.
Require Import leaf_constants.

Local Open Scope Q_scope.

(* ==================== the lambda-order face ==================== *)

(* tlT_hyp_lam asks: for p <= q < N, lam+ does not increase and lam-  *)
(* does not decrease.  On the constant pair both components hold at   *)
(* equality, independent of p and q: the two booleans are closed.     *)
Lemma cp89c_t1_hyp_lam :
  tlT_hyp_lam (tlT_N cp89c_t1_D)
    cp89c_t1_lam_minus cp89c_t1_lam_plus.
Proof.
  intros p q Hpq Hq. split; apply id_refl.
Qed.

(* ==================== the self-justified pair identity ==================== *)

(* the six sums of (2.17)/(2.18) as the tlC instance reads them; the  *)
(* nat-side conversion of the data agrees with them by computation    *)
Definition cp89c_t1_sa1 : Q := tlC_sa1.
Definition cp89c_t1_sb1 : Q := tlC_sb1.
Definition cp89c_t1_sc1 : Q := tlC_sc1.
Definition cp89c_t1_sa2 : Q := tlC_sa2.
Definition cp89c_t1_sb2 : Q := tlC_sb2.
Definition cp89c_t1_sc2 : Q := tlC_sc2.

Lemma cp89c_t1_L_plus_fixed :
  QeqT (tlT_L_plus cp89c_t1_D)
       (tlC_fixed_plus cp89_data_omega_plus
         cp89c_t1_sa1 cp89c_t1_sb1 cp89c_t1_sc1
         Lplus_cert Lminus_cert).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_L_minus_fixed :
  QeqT (tlT_L_minus cp89c_t1_D)
       (tlC_fixed_minus cp89_data_omega_minus
         cp89c_t1_sa2 cp89c_t1_sb2 cp89c_t1_sc2
         Lplus_cert Lminus_cert).
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the certified window of the data constants ==================== *)

Lemma cp89c_t1_Lp_le_LplusD : QleT' tlC_Lp (tlT_L_plus cp89c_t1_D).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_LplusD_le_cert : QleT' (tlT_L_plus cp89c_t1_D) Lplus_cert.
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_Lminus_le_LminusD : QleT' Lminus_cert (tlT_L_minus cp89c_t1_D).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_LminusD_le_Lm : QleT' (tlT_L_minus cp89c_t1_D) tlC_Lm.
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the (2.41) endpoints on the data constants ==================== *)

Lemma cp89c_t1_c41l_lt_LminusD : QltT' cp89_data_c41l (tlT_L_minus cp89c_t1_D).
Proof. vm_compute. apply id_refl. Qed.

Lemma cp89c_t1_LplusD_lt_c41u : QltT' (tlT_L_plus cp89c_t1_D) cp89_data_c41u.
Proof. vm_compute. apply id_refl. Qed.

(* ==================== closure audit ==================== *)

Print Assumptions cp89c_t1_hyp_lam.
Print Assumptions cp89c_t1_L_plus_fixed.
Print Assumptions cp89c_t1_L_minus_fixed.
Print Assumptions cp89c_t1_Lp_le_LplusD.
Print Assumptions cp89c_t1_LplusD_le_cert.
Print Assumptions cp89c_t1_Lminus_le_LminusD.
Print Assumptions cp89c_t1_LminusD_le_Lm.
Print Assumptions cp89c_t1_c41l_lt_LminusD.
Print Assumptions cp89c_t1_LplusD_lt_c41u.
