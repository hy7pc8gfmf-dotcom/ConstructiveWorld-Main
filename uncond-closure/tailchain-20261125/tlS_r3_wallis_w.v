(* ======================================================================= *)
(* File        : tlS_r3_wallis_w.v                                        *)
(* Mission     : the certified bracket of the half log two pi constant    *)
(*               at Wallis depth 40, leaf-split from tlS_r3_wallis.v      *)
(*               (20261126) for sweep-resistant compilation.              *)
(* Statements  : tlR_w_pos, tlR_w_split, tlR_w_sandwich,                  *)
(*               tlR_wclose_small (Lemmas).                               *)
(* Dependencies: tlS_r3_wallis_def, tlS_r3_wallis_fact_leaf, lnkit.       *)
(* Build form  : coqc -native-compiler no -q -Q <tailchain> ""            *)
(*               -Q <zero-axiom-leaves> "" -Q <work> "" <file>            *)
(* ======================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Psatz Lqa.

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

