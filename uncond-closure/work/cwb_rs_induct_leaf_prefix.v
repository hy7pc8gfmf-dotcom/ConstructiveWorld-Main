(* Mission: face psi_prefix_600 of part 4 of cwb_rs_induct, roster      *)
(*   b2-37, donor IEANTN/RosserSchoenfeld/RS12/PsiFiniteBase.lean       *)
(*   line 10: the certified upper bracket carrier of the psi prefix     *)
(*   at 600 stays under 6919 at the donor scale 693148 / 8000000,       *)
(*   real layer annotation psi 600 <= 6919 * 693148 / 8000000.  The     *)
(*   proof reads the kernel acceptance of the block march and passes    *)
(*   it through the block soundness induction from the bracket at 0.    *)
(* Statements: psi_prefix_600 : rsiQleT (rsi_psi_ub 600)                *)
(*   (rsi_QofZ 6919 * rsi_cQ); carried by Set, exact rationals only,    *)
(*   no floats, no statement level Prop.                                *)
(* Dependencies: cwb_rs_induct (rsi_checkPsiBlock_sound_prefix,         *)
(*   rsi_psi_initial_check, rsi_psi_ub, rsi_QofZ, rsi_cQ, rsiQleT,      *)
(*   rsi_qleT_of); stdlib PeanoNat and QArith.QArith; no Coq.Reals,     *)
(*   no classical import.                                              *)
(* References: donor PsiFiniteBase.lean line 10, read-only donor tree;  *)
(*   structure translated, not restated.                               *)
(* Build: coqc -native-compiler no -q -Q <workdir> "" this file.       *)
From Stdlib Require Import PeanoNat QArith.QArith.
Require Import cwb_rs_induct.
Open Scope Q_scope.

Theorem psi_prefix_600 : rsiQleT (rsi_psi_ub 600) (rsi_QofZ 6919 * rsi_cQ).
Proof.
  apply (rsi_checkPsiBlock_sound_prefix 600 0 0 6919).
  - apply Nat.le_refl.
  - exact rsi_psi_initial_check.
  - apply rsi_qleT_of. vm_compute. reflexivity.
Qed.
Print Assumptions psi_prefix_600.
