(* ======================================================================= *)
(* File        : tlS_r3_wallis_wsand.v                                     *)
(* Mission     : the sandwich face of the W bracket: the atanh lower edge   *)
(*               of the depth 40 Wallis product stays strictly below the   *)
(*               atanh upper edge of the product moved by the companion    *)
(*               factor, proven structurally: the argument grows with the  *)
(*               product, the odd partial sum grows with the argument, and *)
(*               the geometric remainder at the larger argument is strictly *)
(*               positive.  No brute force evaluation.                     *)
(* Statements  : tlR_w_sandwich (Lemma).                                   *)
(* Dependencies: Stdlib QArith.QArith, Qfield, ZArith, Psatz, Lqa;         *)
(*               cwb_cp89_lnkit; tlS_r3_wallis_def; tlS_r3_wallis_w;       *)
(*               tlS_r3_wallis_wpins; tlS_r3_wallis_wfaces.                *)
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

Open Scope Q_scope.

Lemma tlR_w_sandwich :
  QltT (tlS_lb 40 (tlR_wallis 40))
       (tlS_ub 40 (tlR_wallis 40 * tlR_wclose 40)).
Proof.
  apply qlt_imp_qltT. unfold tlS_lb, tlS_ub.
  set (x := tlR_wallis 40).
  set (x' := x * tlR_wclose 40).
  assert (Hwc : (1 < tlR_wclose 40)%Q) by (apply qltT_imp_lt, tlR_wclose_mono).
  assert (Hw : (1 <= x)%Q) by (apply qleT_imp_le, tlR_wallis_ge1).
  assert (Hxx' : (x <= x')%Q).
  { unfold x'.
    assert (H1 : (1 * x <= tlR_wclose 40 * x)%Q)
      by (apply Qmult_le_compat_r; [ apply Qlt_le_weak; exact Hwc | lra ]).
    rewrite (Qmult_1_l x) in H1.
    rewrite (Qmult_comm (tlR_wclose 40) x) in H1.
    exact H1. }
  assert (Hx1 : (1 < x)%Q) by (apply qltT_imp_lt, tlR_wallis_one_lt).
  assert (Hx'1 : (1 < x')%Q).
  { unfold x'.
    assert (H1 : (1 * tlR_wclose 40 < x * tlR_wclose 40)%Q)
      by (apply Qmult_lt_compat_r; [ lra | exact Hx1 ]).
    rewrite (Qmult_1_l (tlR_wclose 40)) in H1.
    lra. }
  set (t := tlS_at x).
  set (t' := tlS_at x').
  assert (Ht0 : (0 < t)%Q) by (unfold t; apply tlR_at_pos_strict; exact Hx1).
  assert (Ht1 : (t < 1)%Q) by (unfold t; apply tlR_at_lt1; lra).
  assert (Ht'0 : (0 < t')%Q) by (unfold t'; apply tlR_at_pos_strict; exact Hx'1).
  assert (Ht'1 : (t' < 1)%Q) by (unfold t'; apply tlR_at_lt1; lra).
  assert (Hmono : (t <= t')%Q)
    by (unfold t, t'; apply tlR_at_mono;
          [ lra | lra | exact Hxx' ]).
  assert (Hs : (atanhQ_sum 40 t <= atanhQ_sum 40 t')%Q)
    by (apply qleT_imp_le, tlR_atanhQ_sum_mono;
          [ apply Qlt_le_weak; exact Ht0 | exact Hmono ]).
  assert (Htail : (0 < atanhQ_tail 40 t')%Q)
    by (apply tlR_atanhQ_tail_lt0; [ exact Ht'0 | exact Ht'1 ]).
  lra.
Qed.
