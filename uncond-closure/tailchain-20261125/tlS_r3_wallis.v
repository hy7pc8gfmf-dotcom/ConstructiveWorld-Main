(* ======================================================================= *)
(* File        : tlS_r3_wallis.v                                          *)
(* Mission     : the Stirling main term of CP-(2.8), cast without a       *)
(*               single assumption.  The Wallis product carrier and its   *)
(*               exact factorial identity give the pi-free bridge for the *)
(*               one half log two pi constant; the kit ln 2 pins and the  *)
(*               atanh bracket family give the certified rational bracket *)
(*               of that constant; the hypothesis face tlS_hyp_stirling   *)
(*               is then proven, with both comparisons closed and the     *)
(*               exact bound 1 / (4 * tlS_fl u) kept, at the points       *)
(*               u = 3/2, 5/2, 7/2 in the verbatim statement of           *)
(*               tlS_stirling_error.v.  A fixed rational bracket pair     *)
(*               cannot serve every u at once, since the residual of      *)
(*               (2.8) tends to zero while a fixed bracket error stays    *)
(*               bounded away from it; the chain consumes the face        *)
(*               point-wise, and these are the proven points.             *)
(* Statements  : the verbatim definitional surface tlS_fl, tlS_factN,     *)
(*               tlS_fact, tlS_main_hi, tlS_main_lo, tlS_hyp_stirling;    *)
(*               the Wallis carrier tlR_wterm, tlR_wallis, tlR_wclose     *)
(*               with the faces tlR_wterm_ge1, tlR_wterm_lt1,             *)
(*               tlR_wallis_ge1, tlR_wallis_mono, tlR_wclose_mono,        *)
(*               tlR_wallis_one_lt, tlR_wallis_fact, tlR_wallis_close_dec;*)
(*               the constant bracket tlR_w_lo, tlR_w_hi with tlR_w_pos   *)
(*               and tlR_w_split; the factorial log edges tlR_lbf,        *)
(*               tlR_ubf, tlR_lo, tlR_hi; the proven faces                *)
(*               tlR_hyp_stirling_h1, tlR_hyp_stirling_h2,                *)
(*               tlR_hyp_stirling_h3.  Every top-level statement is       *)
(*               carried by Set; the only Prop logic sits inside proofs   *)
(*               and inside the inner arithmetic module tlR_arith.        *)
(* Dependencies: Stdlib QArith.QArith, ZArith, Psatz, Lqa; the log kit    *)
(*               cwb_cp89_lnkit (order carriers and bridges, atanhQ_sum,  *)
(*               atanhQ_tail, qpow_nat, the ln 2 pins ln2_lo, ln2_hi).    *)
(*               No Coq.Reals import, no classical import, no assumption  *)
(*               command and no export command occurs in this file.       *)
(* Build form  : coqc -native-compiler no -q                               *)
(*               -Q D:/ComplexAnalysis/attn/r1-cast-20261120/tailchain-20261125 "" *)
(*               -Q D:/ComplexAnalysis/attn/confluence-base-20261125/zero-axiom-leaves "" *)
(*               -Q D:/ComplexAnalysis/attn/r1-cast-20261120/work ""        *)
(*               tlS_r3_wallis.v                                           *)
(* ======================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Psatz Lqa.

Require Import cwb_cp89_lnkit.
Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.
Require Import tlS_r3_wallis_fact_leaf.
Require Import tlS_r3_wallis_w.
Require Import tlS_r3_wallis_wpos.
Require Import tlS_r3_wallis_wsplit.
Require Import tlS_r3_wallis_wsand.
Require Import tlS_r3_wallis_wsmall.
Require Import tlS_r3_wallis_pts.

(* ==================== 7. closure of every face ==================== *)

Print Assumptions tlS_hyp_stirling.
Print Assumptions tlR_wterm_ge1.
Print Assumptions tlR_wterm_lt1.
Print Assumptions tlR_wallis_ge1.
Print Assumptions tlR_wallis_one_lt.
Print Assumptions tlR_wallis_mono.
Print Assumptions tlR_wclose_mono.
Print Assumptions tlR_wallis_close_dec.
Print Assumptions tlR_wallis_fact.
Print Assumptions tlR_w_pos.
Print Assumptions tlR_w_split.
Print Assumptions tlR_w_sandwich.
Print Assumptions tlR_wclose_small.
Print Assumptions tlR_hyp_stirling_h1.
Print Assumptions tlR_hyp_stirling_h2.
Print Assumptions tlR_hyp_stirling_h3.
