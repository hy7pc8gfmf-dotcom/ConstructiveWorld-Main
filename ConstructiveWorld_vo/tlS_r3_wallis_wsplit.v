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
