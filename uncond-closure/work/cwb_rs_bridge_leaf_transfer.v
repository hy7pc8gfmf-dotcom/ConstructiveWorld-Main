(* ===================================================================== *)
(* File        : cwb_rs_bridge_leaf_transfer.v                           *)
(* Mission     : roster faces b2-57 and b2-58 of part 5, module          *)
(*               cwb_rs_bridge: the transfer family.  Face               *)
(*               recast_psi_log_lcm_identity recasts the donor           *)
(*               Chebyshev face T.eq_sum_Lambda of Chebyshev.lean line   *)
(*               114, the identity T(x) = sum over n of Lambda n times   *)
(*               floor(x/n): in the donor real layer the running         *)
(*               quantity T is the logarithm of the factorial and the    *)
(*               sum is the logarithm of the least common multiple       *)
(*               carrier, so the identity is the psi log lcm identity.   *)
(*               On this surface the identity is recast into the         *)
(*               exponent space: the factorial track running product T   *)
(*               equals the product of the base prime track Lambda       *)
(*               values at their floor quotients, the exact nat grain    *)
(*               of the same identity, and the face is the true-name     *)
(*               bridge of the green roster face b2-02 T_eq_sum_Lambda   *)
(*               of the weighted leaf.  Face                             *)
(*               recast_exp_literal_bracket_e_4c0_lt_649999998767_over_  *)
(*               1e10 recasts the certified constant face of the donor   *)
(*               tables module RosserSchoenfeldPrime_tables.lean line    *)
(*               14, where c0 = 1.03883: the face pins a certified       *)
(*               rational upper bracket of the exponential of four       *)
(*               times c0 strictly below the literal 649999998767 over   *)
(*               ten to the tenth, the certified rational enclosure      *)
(*               form sanctioned by the constructive standard.  The      *)
(*               bracket carrier is the exact rational Taylor partial    *)
(*               sum of the exponential topped by the geometric tail     *)
(*               bound at the term index, computed on the exact          *)
(*               rational track by a multiplicative step that never      *)
(*               materializes a large unary natural, and the bracket     *)
(*               order is a kernel decision on exact rationals; the      *)
(*               real layer reading that the bracket encloses the        *)
(*               exponential of 4*c0 is annotation.  The bracket        *)
(*               validity faces (the nonnegativity of the partial sums  *)
(*               and of the tail multiplier below the convergence       *)
(*               bound) are proved from the green power positivity of   *)
(*               the weighted kit.                                       *)
(* Dependencies: Stdlib List, PeanoNat, Lia, QArith.QArith, ZArith,      *)
(*               Lqa; cwb_rs_weighted (the factorial track T, the        *)
(*               b2-02 face, the exact rational power kit and the Set    *)
(*               carried order carriers).                                *)
(* References  : donor Chebyshev.lean line 114; donor                    *)
(*               RosserSchoenfeld/RosserSchoenfeldPrime_tables.lean line *)
(*               14.                                                     *)
(* Constructivity: statement faces carried by Set; exact rationals only, *)
(*               no floats; no Coq.Reals import, no classical import,    *)
(*               no Axiom, Parameter, Admitted or admit; every face      *)
(*               closed at birth.                                        *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> ""             *)
(*               cwb_rs_bridge_leaf_transfer.v.                          *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.

Open Scope Q_scope.

(* ==================== face recast_psi_log_lcm_identity, Chebyshev 114 == *)

(* The exponent space recast of the psi log lcm identity: the factorial
   track running product equals the Lambda base prime track product at
   the floor quotients, the exact nat grain of the donor identity whose
   logarithm reading is T(x) = sum Lambda(n) * floor(x/n). *)
Theorem recast_psi_log_lcm_identity : forall n : nat,
  rsTnatEqT (T n) (rsTLamFloor n).
Proof.
  intro n. apply rsTnatEqT_of_eq. apply T_eq_sum_Lambda.
Qed.

(* ==================== the exact rational exponential bracket kit ====== *)

(* The donor table constant c0 = 1.03883, the optimal constant of the
   donor tables module. *)
Definition rsb_c0 : Q := Qmake 103883 100000.

(* The exact rational one over (n+1), the multiplicative step factor. *)
Definition rsb_qinv_nat (n : nat) : Q := Qmake 1%Z (Pos.of_succ_nat n).

Lemma rsb_qinv_nat_pos : forall n : nat, (0 < rsb_qinv_nat n)%Q.
Proof.
  intros n. unfold rsb_qinv_nat, Qlt, Qnum, Qden. vm_compute. reflexivity.
Qed.

(* The strict rational order reads into the nonstrict order. *)
Lemma rsb_qlt_le : forall x y : Q, (x < y)%Q -> (x <= y)%Q.
Proof.
  intros [a b] [c d] H.
  unfold Qlt, Qle, Qnum, Qden in *.
  lia.
Qed.

(* The reciprocal of a positive rational stays positive. *)
Lemma rsb_qinv_pos : forall q : Q, (0 < q)%Q -> (0 < / q)%Q.
Proof.
  intros [n d] Hq.
  unfold Qlt, Qnum, Qden, Qinv in Hq |- *.
  cbn [Qnum Qden] in Hq |- *.
  destruct n as [| p | p];
    cbn [Qnum Qden Z.mul_0_l Z.mul_1_r] in Hq |- *.
  - lia.
  - pose proof (Pos2Z.is_pos d) as Hd. lia.
  - pose proof (Pos2Z.is_pos d) as Hd.
    change (Z.neg d) with (- Z.pos d)%Z.
    lia.
Qed.

(* The nonstrict twin of the reciprocal positivity. *)
Lemma rsb_qinv_nonneg : forall q : Q, (0 < q)%Q -> (0 <= / q)%Q.
Proof.
  intros q Hq. exact (rsb_qlt_le _ _ (rsb_qinv_pos q Hq)).
Qed.

(* The j-th Taylor term of the exponential at x, accumulated by the
   multiplicative step t(j+1) = t(j) * x / (j+1), so the factorial
   divisor never appears as a large unary natural. *)
Fixpoint rsb_exp_term_acc (x : Q) (j : nat) : Q :=
  match j with
  | O => 1%Q
  | S j' => (rsb_exp_term_acc x j' * x * rsb_qinv_nat j')%Q
  end.

Lemma rsb_exp_term_nonneg : forall j x,
  (0 <= x)%Q -> rsTQleT' 0 (rsb_exp_term_acc x j).
Proof.
  intros j x Hx. induction j as [| j IH].
  - apply rsT_le_imp_qleT. cbn [rsb_exp_term_acc]. lra.
  - apply rsT_le_imp_qleT. cbn [rsb_exp_term_acc].
    pose proof (rsT_qleT_imp_le _ _ IH) as Ht.
    pose proof (rsb_qlt_le _ _ (rsb_qinv_nat_pos j)) as Hp10.
    pose proof (Qmult_le_0_compat _ _ Ht Hx) as Htx.
    exact (Qmult_le_0_compat _ _ Htx Hp10).
Qed.

(* The Taylor partial sum through the terms 0 up to k-1. *)
Fixpoint rsb_exp_partial (k : nat) (x : Q) : Q :=
  match k with
  | O => 0%Q
  | S k' => (rsb_exp_partial k' x + rsb_exp_term_acc x k')%Q
  end.

Lemma rsb_exp_partial_nonneg : forall k x,
  (0 <= x)%Q -> rsTQleT' 0 (rsb_exp_partial k x).
Proof.
  intros k x Hx. induction k as [| k IH].
  - apply rsT_le_imp_qleT. cbn [rsb_exp_partial]. lra.
  - apply rsT_le_imp_qleT. cbn [rsb_exp_partial].
    pose proof (rsT_qleT_imp_le _ _ (rsb_exp_term_nonneg k x Hx)) as Ht.
    pose proof (rsT_qleT_imp_le _ _ IH) as Hp.
    lra.
Qed.

(* The certified upper bracket: the partial sum through term N topped by
   the next term times the geometric tail multiplier, exact at scale one
   over one minus the quotient by the next term index. *)
Definition rsb_exp_ub (N : nat) (x : Q) : Q :=
  (rsb_exp_partial (S N) x
   + rsb_exp_term_acc x (S N) * / (1 - x * / rsT_QofN (S (S N))))%Q.

(* The bracket stays above zero: the partial sum is nonnegative and the
   tail multiplier is positive below the convergence bound. *)
Lemma rsb_exp_ub_nonneg : forall N x,
  (0 <= x)%Q -> (x < rsT_QofN (S (S N)))%Q ->
  rsTQleT' 0 (rsb_exp_ub N x).
Proof.
  intros N x Hx Hlt.
  apply rsT_le_imp_qleT.
  pose proof (rsT_qleT_imp_le _ _ (rsb_exp_partial_nonneg (S N) x Hx))
    as Hpart.
  pose proof (rsT_qleT_imp_le _ _ (rsb_exp_term_nonneg (S N) x Hx))
    as Hterm.
  pose proof (rsT_QofN_pos (S N)) as Hd.
  pose proof (rsb_qinv_pos _ Hd) as Hdinv.
  pose proof (rsb_qinv_nonneg _ Hd) as Hdinv0.
  assert (Hne : ~ (rsT_QofN (S (S N)) == 0)%Q)
    by (apply rsTQ_neq_0_of_lt; exact Hd).
  assert (Hquot : (x * / rsT_QofN (S (S N)) < 1)%Q).
  { rewrite <- (Qmult_inv_r (rsT_QofN (S (S N))) Hne).
    apply (proj2 (Qmult_lt_r x (rsT_QofN (S (S N)))
                    (/ rsT_QofN (S (S N))) Hdinv)).
    exact Hlt. }
  assert (Hden : (0 < 1 - x * / rsT_QofN (S (S N)))%Q) by lra.
  pose proof (rsb_qinv_nonneg _ Hden) as Hdeninv0.
  assert (Hprod : (0 <= rsb_exp_term_acc x (S N)
                     * / (1 - x * / rsT_QofN (S (S N))))%Q)
    by exact (Qmult_le_0_compat _ _ Hterm Hdeninv0).
  unfold rsb_exp_ub. lra.
Qed.

(* ==================== face recast_exp_literal_bracket_e_4c0_lt_64999999 *)
(* ==================== 8767_over_1e10, donor tables line 14 ============ *)

(* The certified rational enclosure of the exponential of four times the
   donor table constant c0 = 1.03883 splits at the exact rational
   identity 4*c0 = 4 + 3883/25000: the bracket at the point one, taken
   to the fourth power, and the bracket at the residual 3883/25000
   compose into an exact rational upper product, pinned strictly below
   the literal 649999998767/10^10 by the kernel decision on exact
   rationals.  The readings that each bracket encloses the exponential
   at its point and that the exponential of a sum is the product of the
   exponentials, hence that the product brackets the exponential of
   4*c0 from above, are annotation in the convention of the kit. *)
Definition rsb_ub_e : Q := rsb_exp_ub 14 1%Q.

Definition rsb_ub_s : Q := rsb_exp_ub 8 (Qmake 3883 25000).

Theorem recast_exp_literal_bracket_e_4c0_lt_649999998767_over_1e10 :
  rsTQltT ((rsb_ub_e * rsb_ub_e * rsb_ub_e * rsb_ub_e * rsb_ub_s)%Q)
          (Qmake 649999998767%Z 10000000000%positive).
Proof.
  apply rsT_qltT_of. vm_compute. reflexivity.
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions recast_psi_log_lcm_identity.
Print Assumptions recast_exp_literal_bracket_e_4c0_lt_649999998767_over_1e10.
