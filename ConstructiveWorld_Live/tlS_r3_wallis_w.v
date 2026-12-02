(* Mission: R3 Wallis-product tailchain face.
   Dependencies: the standard library.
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
Open Scope Q_scope.

(* ==================== 4. the certified bracket of the constant ==================== *)

(* The lower edge: twice the kit ln 2 pin plus the atanh lower edge of
   the Wallis product at depth 40. *)
Definition tlR_w_lo : Q := 2 * ln2_lo + tlS_lb 40 (tlR_wallis 40).

(* The upper edge: twice the kit ln 2 pin plus the atanh upper edge of
   the Wallis product moved by the companion factor. *)
Definition tlR_w_hi : Q :=
  2 * ln2_hi + tlS_ub 40 (tlR_wallis 40 * tlR_wclose 40).

