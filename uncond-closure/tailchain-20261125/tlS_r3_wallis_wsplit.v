(* ======================================================================= *)
(* File        : tlS_r3_wallis_wsplit.v                                    *)
(* Mission     : the split face of the W bracket: the lower edge stays     *)
(*               strictly below the upper edge, proven structurally: the   *)
(*               ln 2 bracket carries a nonnegative gap and the sandwich   *)
(*               face carries the strict side.  No brute force evaluation. *)
(* Statements  : tlR_w_split (Lemma).                                      *)
(* Dependencies: Stdlib QArith.QArith, Qfield, ZArith, Psatz, Lqa;         *)
(*               cwb_cp89_lnkit; tlS_r3_wallis_def; tlS_r3_wallis_w;       *)
(*               tlS_r3_wallis_wpins; tlS_r3_wallis_wfaces;                *)
(*               tlS_r3_wallis_wsand.                                      *)
(* Build form  : coqc -native-compiler no -q -Q <tailchain> ""            *)
(*               -Q <zero-axiom-leaves> "" -Q <work> "" <file>            *)
(* ======================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Psatz Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.
Require Import tlS_r3_wallis_w.
Require Import tlS_r3_wallis_wpins.
Require Import tlS_r3_wallis_wfaces.
Require Import tlS_r3_wallis_wsand.

Open Scope Q_scope.

Lemma tlR_w_split : QltT tlR_w_lo tlR_w_hi.
Proof.
  apply qlt_imp_qltT. unfold tlR_w_lo, tlR_w_hi.
  assert (Hgap : (ln2_lo <= ln2_hi)%Q).
  { pose proof (qeqT_imp_qeq _ _ cp89_ln2_lo_pin) as Hlo.
    pose proof (qeqT_imp_qeq _ _ cp89_ln2_hi_pin) as Hhi.
    rewrite Hlo, Hhi.
    assert (Ht : (0 <= q1m_tail half1 40)%Q).
    { apply (qleT_imp_le _ _ (cp89_q1m_tail_pos half1 40
              (le_imp_qleT 0 half1 (Qlt_le_weak 0 half1 cp89_half1_pos))
              (qlt_imp_qltT half1 1 cp89_half1_lt1))). }
    lra. }
  assert (Hsand : (tlS_lb 40 (tlR_wallis 40)
                   < tlS_ub 40 (tlR_wallis 40 * tlR_wclose 40))%Q)
    by (apply qltT_imp_lt, tlR_w_sandwich).
  lra.
Qed.
