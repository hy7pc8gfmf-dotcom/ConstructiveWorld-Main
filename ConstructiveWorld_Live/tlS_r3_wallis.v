(* Mission: R3 Wallis-product tailchain face.
   Dependencies: tlS_r3_wallis_w.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lqa.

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
