(* ======================================================================= *)
(* File        : cwb_rs_rec60.v                                           *)
(* Mission     : roster faces b2-25 through b2-36 of the cwb_rs_rec60     *)
(*               batch: the milestone donor faces factorial_E_nonneg and  *)
(*               factorial_E_first of the Rosser Schoenfeld module        *)
(*               RosserSchoenfeld/RS12/PsiRecurrence.lean lines 8 and 17, *)
(*               the donor faces kernel_log_two, kernel_log_three,        *)
(*               kernel_log_five, kernel_log_seven,                       *)
(*               kernel_log_eleven and kernel_log_thirteen of             *)
(*               RosserSchoenfeld/RS12/KernelLogs.lean lines 23, 32, 41,  *)
(*               50, 59 and 68, the donor face factorial_slope_le of      *)
(*               RosserSchoenfeld/RS12/Constants.lean line 301, the       *)
(*               donor face factorial_weight_abs_sum_le of                *)
(*               RosserSchoenfeld/RS12/Constants.lean line 288, the       *)
(*               donor face factorial_upper of                            *)
(*               RosserSchoenfeld/RS12/FactorialUpper.lean line 25, and   *)
(*               the milestone donor face psi_factorial_recurrence of     *)
(*               RosserSchoenfeld/RS12/PsiRecurrence.lean line 33,        *)
(*               namespace RS12Factorial, cast on the pure constructive   *)
(*               surface of the zero-axiom standard.  The first donor     *)
(*               face reads: for every real point y, zero is at most the  *)
(*               E face of the scaled certificate weights.  The second    *)
(*               donor face reads: for every real point y of the half     *)
(*               open interval from 1 to 60, one is at most the E face.   *)
(*               The donor proof of the first face unfolds the E face to  *)
(*               the scaled floor numerator, reduces the point to its     *)
(*               remainder below the period through the balanced floor    *)
(*               period face, reads the pointwise block bound there, and  *)
(*               concludes by the nonnegativity of the block lower bound  *)
(*               and of the scale.  The donor proof of the second face    *)
(*               reads the pointwise block bound directly at the point,   *)
(*               which sits in the scale block from 1 to 59, and passes   *)
(*               the order through the scale division.  Both casts keep   *)
(*               the donor proof steps in this order; the point quantier  *)
(*               travels as the nat point quantifier, because the E face  *)
(*               of the sandbox reads its point through the nat floor     *)
(*               carrier of E_realWeights, and the half open interval     *)
(*               membership of the second face travels as the pair of     *)
(*               nat point bounds from one to sixty.                      *)
(*               The third through eighth donor faces read: the real      *)
(*               logarithm of 2 is at most 0.693148, the real logarithm   *)
(*               of 3 is at most 1.098613, the real logarithm of 5 is at  *)
(*               most 1.609438, the real logarithm of 7 is at most        *)
(*               1.945911, the real logarithm of 11 is at most            *)
(*               2.397896, and the real logarithm of 13 is at most        *)
(*               2.564950.  Each donor proof    *)
(*               evaluates the certified rational Taylor upper endpoint   *)
(*               of the computable log at its point with the kernel and   *)
(*               transfers the endpoint to the real logarithm.  That      *)
(*               endpoint transfer has no counterpart on the rational     *)
(*               carrier, so each cast takes the certified rational       *)
(*               enclosure form sanctioned by the constructive standard:  *)
(*               the certified upper bracket of the constructive log at   *)
(*               the point is pinned below the donor endpoint by the      *)
(*               kernel computation on exact rationals; upstream face     *)
(*               not consumed.  For the point 2 the bracket is the        *)
(*               carrier rsT_ub 40 2 of the gated atanh bracket kit of    *)
(*               the leaf cwb_rs_weighted.  For the points 3, 5, 7, 11    *)
(*               and 13 the bracket is the matching per term carrier of   *)
(*               the same kit, twice the certified depth 40 bracket of    *)
(*               the substitution values rsT_tq 2, rsT_tq 4, rsT_tq 6,    *)
(*               rsT_tq 10 and rsT_tq 12.  The reading  *)
(*               that the brackets enclose the real logarithms is         *)
(*               annotation, in the same           *)
(*               convention as the gated numeric check faces              *)
(*               rsT_T2_check_lo and rsT_T2_check_hi of the kit leaf;     *)
(*               the order facts themselves are Q facts.                  *)
(* Statement   : factorial_E_nonneg, the pointwise donor form: for every  *)
(*               nat point y, the Set-carried rational order rsTQleT'     *)
(*               holds between zero and the scaled weighted floor fold    *)
(*               fold_right (fun dw acc => snd dw * rsT_QofN (y / fst dw) *)
(*               + acc) 0 (realWeights factorialWeights), the E face of   *)
(*               the scaled certificate table.  factorial_E_first, the    *)
(*               interval donor form: for every nat point y with the      *)
(*               bounds rsTnatLeT 1 y and rsTnatLtT y 60, the same order  *)
(*               carrier holds between one and the same fold.             *)
(*               kernel_log_two, the enclosure donor form: the Set        *)
(*               carried rational order rsTQleT' holds between the        *)
(*               certified upper bracket rsT_ub 40 2 and the pinned       *)
(*               donor endpoint Qmake 693148 1000000.  kernel_log_three,  *)
(*               the enclosure donor form at the point 3: the same order  *)
(*               carrier holds between the per term certified upper       *)
(*               bracket, twice the certified depth 40 bracket of the     *)
(*               substitution value rsT_tq 2, and the pinned donor        *)
(*               endpoint Qmake 1098613 1000000.  kernel_log_five, the    *)
(*               enclosure donor form at the point 5: the same order      *)
(*               carrier holds between the per term certified upper       *)
(*               bracket, twice the certified depth 40 bracket of the     *)
(*               substitution value rsT_tq 4, and the pinned donor        *)
(*               endpoint Qmake 1609438 1000000.  kernel_log_seven, the   *)
(*               enclosure donor form at the point 7: the same order      *)
(*               carrier holds between the per term certified upper       *)
(*               bracket, twice the certified depth 40 bracket of the     *)
(*               substitution value rsT_tq 6, and the pinned donor        *)
(*               endpoint Qmake 1945911 1000000.  kernel_log_eleven, the  *)
(*               enclosure donor form at the point 11: the same order     *)
(*               carrier holds between the per term certified upper       *)
(*               bracket, twice the certified depth 40 bracket of the     *)
(*               substitution value rsT_tq 10, and the pinned donor       *)
(*               endpoint Qmake 2397896 1000000.  kernel_log_thirteen,    *)
(*               the enclosure donor form at the point 13: the same       *)
(*               order carrier holds between the per term certified       *)
(*               upper bracket, twice the certified depth 40 bracket of   *)
(*               the substitution value rsT_tq 12, and the pinned donor   *)
(*               endpoint Qmake 2564950 1000000.  factorial_slope_le,     *)
(*               the slope donor form: the Set carried rational order     *)
(*               rsTQleT' holds between the rational linear combination   *)
(*               of the six pinned endpoints weighted by the table       *)
(*               computed coefficients of the log faces, the fold        *)
(*               rsC_coeff of the p-adic exponents of the certificate    *)
(*               table, and the pinned donor wall Qmake 1016 1000; the    *)
(*               six pinned coefficient faces certify that the table     *)
(*               coefficients equal the six expansion rationals of the   *)
(*               donor expansion, and the companion order face           *)
(*               rsC_slope_bracket_le composes the six cast log faces    *)
(*               themselves below the same wall.  The eighth donor face  *)
(*               reads: the absolute weight sum of the certificate       *)
(*               table, the table fold of the entry weight magnitudes,   *)
(*               is at most the integer 170000000; the cast carries the  *)
(*               same fold as a rational and pins it below the same      *)
(*               integer by the kernel computation on exact rationals.   *)
(*               The ninth donor face reads: for every real point x      *)
(*               above 500000, the weighted T sum of the scaled          *)
(*               certificate table is at most 1.021 x; the cast carries *)
(*               the coefficient algebra of the donor conclusion in the  *)
(*               certified rational enclosure form: the anchor face      *)
(*               composes the point 2 and point 5 log faces below the    *)
(*               donor anchor 14, and the deliverable face composes the  *)
(*               slope face and the absolute weight sum face below the   *)
(*               donor wall 1.021 over the anchor quotient 14 over       *)
(*               500000; the T fold harness of the donor travels in the  *)
(*               exponential bracket encoding of the kit leaf and is    *)
(*               not consumed in statement form.  The tenth donor face   *)
(*               reads: for every real point x above 500000, psi x is at *)
(*               most 1.021 x plus psi (x / 60).  The cast carries the   *)
(*               donor assembly as the three component Set package: the  *)
(*               harness instance of the sandbox face psi_diff_le_       *)
(*               weighted (the roster face b2-09 of the gated leaf       *)
(*               cwb_rs_weighted) at the certificate table with the      *)
(*               period 60, the negative weight zero, the scale one and  *)
(*               the full support 360360, whose E side hypotheses are    *)
(*               discharged in the nat E carrier of the harness through  *)
(*               the zero weight equation and the index one anchor       *)
(*               rsC_nu 1 = 1000000 of the b2-05 table; the donor wall   *)
(*               of the roster face b2-35; and the scaled E side witness *)
(*               of the harness at the block point 30 through the roster *)
(*               faces b2-25 and b2-26.  Every statement is              *)
(*               carried by Set; the order algebra lives in Prop inside   *)
(*               the proofs only.                                         *)
(* Dependencies: Stdlib List QArith.QArith PeanoNat ZArith Lia, and the     *)
(*               leaves cwb_rs_weighted (the table factorialWeights, the  *)
(*               floor numerator floorNumerator, the scaled table         *)
(*               realWeights, the scale weightScale, the E face           *)
(*               E_realWeights, the order carriers and their passages),   *)
(*               cwb_rs_balanced (the period positivity rsB_period_pos,   *)
(*               the divisor certificate factorialWeights_allDivisors,    *)
(*               the floor balance factorial_floor_balance, the period    *)
(*               face floorNumerator_mod_period, the block lower bound    *)
(*               rsB_blockLower) and cwb_rs_balanced_leaf_period (the     *)
(*               pointwise block bound factorial_period_bound) of the     *)
(*               same directory.                                          *)
(* Build       : coqc -native-compiler no -q -Q <workdir> ""              *)
(*               cwb_rs_rec60.v                                           *)
(* ======================================================================= *)

From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.
Require Import cwb_rs_balanced_leaf_period.

(* ==================== the order transport step ==================== *)

(* The order test is invariant under the rational equality on both of
   its arguments.  The proof is the application of the standard library
   morphism instance Qleb_comp, which carries the test through the
   equality as a Leibniz equation on booleans. *)
Lemma rec60_qle_transport : forall a b c d : Q,
  Qeq a b -> Qeq c d ->
  Qle_bool a c = true -> Qle_bool b d = true.
Proof.
  intros a b c d Hab Hcd H.
  rewrite <- (Qleb_comp a b Hab c d Hcd).
  exact H.
Qed.

(* ==================== the deliverable face ==================== *)

(* Donor face (RosserSchoenfeld/RS12/PsiRecurrence.lean, line 8,
   namespace RS12Factorial): zero is at most E (realWeights
   factorialWeights) y for every point y.  The proof is the donor
   proof.  First the period face floorNumerator_mod_period of the
   roster, applied at the period 360360 with the divisor certificate
   and the floor balance, reduces the floor numerator at the point y to
   the floor numerator at the remainder point y mod 360360 (donor step
   floorNumerator_mod_period factorialWeights (0 < 360360)
   factorial_weights_divisors factorial_floor_balance).  Second the
   pointwise block bound factorial_period_bound at the remainder point
   puts the block lower bound below the floor numerator there (donor
   step hb); the block lower bound is the certificate scale on the
   block from 1 to 59 and zero elsewhere, so it is nonnegative in both
   branches of its boolean test (donor step hn).  Third the chain of
   equalities from the E face E_realWeights through the period reading
   and the division congruence carries the order test from the scaled
   remainder numerator back to the scaled weighted floor fold (donor
   step div_nonneg: the numerator and the scale are nonnegative). *)
Theorem factorial_E_nonneg :
  forall y : nat,
    rsTQleT' 0%Q
      (fold_right (fun dw acc => (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                  0%Q (realWeights factorialWeights)).
Proof.
  intro y.
  (* the remainder point of the donor reduction *)
  assert (Hmolt : rsTnatLtT (y mod 360360%nat) 360360%nat).
  { apply rsTnatLtT_of_lt. apply (Nat.mod_upper_bound y 360360%nat).
    intro H0. vm_compute in H0. discriminate H0. }
  (* the period face of the roster, at the certificate period *)
  assert (Hmod := floorNumerator_mod_period factorialWeights 360360%nat
                    rsB_period_pos factorialWeights_allDivisors
                    factorial_floor_balance y).
  assert (Hqeq : Qeq (floorNumerator factorialWeights y)
                     (floorNumerator factorialWeights (y mod 360360%nat))).
  { exact (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ Hmod)). }
  (* the scaled reading of the E face, and the division congruence *)
  assert (Hfold := E_realWeights factorialWeights y).
  assert (Hchain : Qeq
    (fold_right (fun dw acc => (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                0%Q (realWeights factorialWeights))
    (Qdiv (floorNumerator factorialWeights (y mod 360360%nat)) weightScale)).
  { exact (Qeq_trans _ _ _ Hfold
             (Qdiv_comp _ _ Hqeq _ _ (Qeq_refl weightScale))). }
  (* the block bound at the remainder point *)
  pose proof (factorial_period_bound (y mod 360360%nat) Hmolt) as Hbound.
  assert (Hle := rsT_qleT_imp_le _ _ Hbound).
  (* the block lower bound is nonnegative in both branches *)
  assert (Hblnn : Qle 0%Q (rsB_blockLower (y mod 360360%nat))).
  { unfold rsB_blockLower.
    destruct (andb (Nat.ltb 0 (y mod 360360%nat))
                   (Nat.ltb (y mod 360360%nat) 60)).
    - change (Qle 0%Q weightScale).
      apply (proj1 (Qle_bool_iff 0%Q weightScale)).
      vm_compute. reflexivity.
    - change (Qle 0%Q 0%Q). apply Qle_refl. }
  assert (Hfn : Qle 0%Q (floorNumerator factorialWeights (y mod 360360%nat))).
  { exact (Qle_trans 0%Q (rsB_blockLower (y mod 360360%nat))
             (floorNumerator factorialWeights (y mod 360360%nat)) Hblnn Hle). }
  (* the scale is positive, so the scaled numerator stays nonnegative *)
  assert (Hsnn : Qle 0%Q (Qinv weightScale)).
  { apply (proj1 (Qle_bool_iff 0%Q (Qinv weightScale))).
    vm_compute. reflexivity. }
  assert (Hdiv : Qle_bool 0%Q
                   (Qdiv (floorNumerator factorialWeights (y mod 360360%nat))
                         weightScale) = true).
  { apply (proj2 (Qle_bool_iff _ _)).
    unfold Qdiv.
    exact (Qmult_le_0_compat (floorNumerator factorialWeights
                               (y mod 360360%nat))
             (Qinv weightScale) Hfn Hsnn). }
  (* the order test at the fold point *)
  pose proof (rec60_qle_transport 0%Q 0%Q
                (Qdiv (floorNumerator factorialWeights (y mod 360360%nat))
                      weightScale)
                (fold_right (fun dw acc =>
                               (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                            0%Q (realWeights factorialWeights))
                (Qeq_refl 0%Q) (Qeq_sym _ _ Hchain) Hdiv) as Htest.
  apply (rsT_qleT_of 0%Q
           (fold_right (fun dw acc => (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                       0%Q (realWeights factorialWeights)) Htest).
Qed.

(* ==================== the first multiplicative interval ==================== *)

(* Donor face (RosserSchoenfeld/RS12/PsiRecurrence.lean, line 17,
   namespace RS12Factorial): one is at most E (realWeights
   factorialWeights) y for every point y of the half open interval from
   1 to 60.  The proof is the donor proof.  The interval membership of
   the donor becomes the pair of nat point bounds from one to sixty
   (donor steps hlo and hhi).  The point sits below the period, so the
   pointwise block bound factorial_period_bound of the roster applies
   at the point (donor step hb); the bounds put the point into the
   scale block from 1 to 59, so the block lower bound of the bound face
   reduces to the certificate scale (donor step if_pos).  The chain of
   equalities from the E face E_realWeights carries the order through
   the product with the inverse scale, and the product step
   Qmult_le_compat_r moves the order from the scaled numerator to the
   product form (donor step linarith). *)
Theorem factorial_E_first :
  forall y : nat,
    rsTnatLeT 1 y ->
    rsTnatLtT y 60%nat ->
    rsTQleT' 1%Q
      (fold_right (fun dw acc => (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                  0%Q (realWeights factorialWeights)).
Proof.
  intros y Hlo Hhi.
  (* the nat bounds of the donor interval reading *)
  assert (Hloy : (1 <= y)%nat) by exact (rsTnatLeT_imp_le 1 y Hlo).
  assert (Hhiy : (y < 60)%nat).
  { unfold rsTnatLtT in Hhi. destruct (Nat.ltb y 60%nat) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - destruct Hhi. }
  (* the point sits below the period *)
  assert (Hlt360 : (y < 360360%nat)%nat).
  { apply (Nat.lt_trans y 60%nat 360360%nat Hhiy).
    apply Nat.ltb_lt. vm_compute. reflexivity. }
  assert (Hmolt : rsTnatLtT y 360360%nat) by (apply rsTnatLtT_of_lt; exact Hlt360).
  pose proof (factorial_period_bound y Hmolt) as Hb.
  (* the block lower bound reduces to the certificate scale *)
  assert (Hbl : rsB_blockLower y = weightScale).
  { unfold rsB_blockLower.
    assert (H0lt : (0 < y)%nat) by exact Hloy.
    rewrite (proj2 (Nat.ltb_lt 0%nat y) H0lt).
    rewrite (proj2 (Nat.ltb_lt y 60%nat) Hhiy).
    reflexivity. }
  rewrite Hbl in Hb.
  assert (Hle := rsT_qleT_imp_le _ _ Hb).
  (* the constant steps: one below the scale, zero below the inverse scale *)
  assert (H1w : Qle 1%Q weightScale).
  { apply (proj1 (Qle_bool_iff 1%Q weightScale)). vm_compute. reflexivity. }
  assert (H1fy : Qle 1%Q (floorNumerator factorialWeights y)).
  { exact (Qle_trans 1%Q weightScale (floorNumerator factorialWeights y)
             H1w Hle). }
  assert (Hsnn : Qle 0%Q (Qinv weightScale)).
  { apply (proj1 (Qle_bool_iff 0%Q (Qinv weightScale))).
    vm_compute. reflexivity. }
  (* the product step of the donor linarith: the order passes from the
     scale to the scaled numerator under the product with the inverse
     scale *)
  assert (Hprod : Qle_bool (Qmult weightScale (Qinv weightScale))
                    (Qmult (floorNumerator factorialWeights y)
                           (Qinv weightScale)) = true).
  { apply (proj2 (Qle_bool_iff _ _)).
    exact (Qmult_le_compat_r weightScale (floorNumerator factorialWeights y)
             (Qinv weightScale) Hle Hsnn). }
  (* the scale cancels against its inverse: the kernel computation
     certifies the nonzero scale *)
  assert (Hs0 : ~ Qeq weightScale 0%Q).
  { intro Hs. vm_compute in Hs. inversion Hs. }
  assert (Hinv : Qeq (Qmult weightScale (Qinv weightScale)) 1%Q)
    by exact (Qmult_inv_r weightScale Hs0).
  (* the scaled reading of the E face *)
  assert (Hfold := E_realWeights factorialWeights y).
  assert (Hcd : Qeq (Qmult (floorNumerator factorialWeights y)
                          (Qinv weightScale))
                    (fold_right (fun dw acc =>
                                   (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                                0%Q (realWeights factorialWeights))).
  { apply (Qeq_sym _ _).
    exact (Qeq_trans _ _ _ Hfold (Qeq_refl _)). }
  (* the order test at the fold point *)
  pose proof (rec60_qle_transport (Qmult weightScale (Qinv weightScale)) 1%Q
                (Qmult (floorNumerator factorialWeights y)
                       (Qinv weightScale))
                (fold_right (fun dw acc =>
                               (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                            0%Q (realWeights factorialWeights))
                Hinv Hcd Hprod)
    as Htest.
  apply (rsT_qleT_of 1%Q
           (fold_right (fun dw acc => (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                       0%Q (realWeights factorialWeights)) Htest).
Qed.

(* ==================== the kernel log bound at the point 2 ==================== *)

(* Donor face (RosserSchoenfeld/RS12/KernelLogs.lean, line 23,
   namespace RS12Factorial): Real.log 2 is at most 0.693148.  The donor
   proof calls the certified endpoint face log_le_of_endpoint at the
   point 2, the depth 20 and the rational endpoint 693148/1000000: the
   membership face of the computable log bounds the real logarithm by
   the kernel evaluated endpoint, and the kernel decision procedure
   certifies the endpoint comparison.  On this surface the certified
   upper bracket of the constructive log at the point 2 is the carrier
   rsT_ub 40 2 of the gated atanh bracket kit of the leaf
   cwb_rs_weighted: the certified tail bound rsT_atanhQ_tail_pos, the
   one-step refinement face rsT_atanhQ_refine and the bracket faces
   rsT_pair_valid, rsT_lb_deepen and rsT_refine certify the bracket
   pair around the series partial sums at every depth, and the depth 40
   is the depth of the gated numeric cross check faces rsT_T2_check_lo
   and rsT_T2_check_hi of the kit leaf.  The face below is the
   certified rational enclosure form of the donor face: the pinned
   order fact rsTQleT' (rsT_ub 40 2) (Qmake 693148 1000000) is a Q
   fact certified by the kernel computation on exact rationals, and
   the reading that the bracket encloses the real logarithm of 2 is
   annotation.  Upstream face not consumed; the donor endpoint
   transfer is replaced by the certified rational enclosure fallback
   of the constructive standard. *)
Theorem kernel_log_two :
  rsTQleT' (rsT_ub 40 2) (Qmake 693148%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. Qed.

(* Donor face (RosserSchoenfeld/RS12/KernelLogs.lean, line 32,
   namespace RS12Factorial): Real.log 3 is at most 1.098613.  The donor
   proof calls the same certified endpoint face at the point 3, the
   depth 20 and the rational endpoint 1098613/1000000.  On this
   surface the constructive log at the point 3 is the real layer
   reading of twice the artanh of the substitution value rsT_tq 2 of
   the kit leaf: the kit per term faces give rsT_tq_nonneg and
   rsT_tq_lt_one for the substitution range, rsT_atanhQ_sum for the
   depth 40 partial sum of the all positive artanh series, and
   rsT_atanhQ_tail for the certified geometric tail bound at that
   depth.  The certified upper bracket of the per term carrier is
   therefore twice the sum of the partial sum and the certified tail,
   the same reading that the kit upper bracket rsT_ub carries term by
   term at every summand index.  The face below pins that bracket
   below the donor endpoint by the kernel computation on exact
   rationals; upstream face not consumed; the real logarithm reading
   is annotation in the convention of the kit leaf. *)
Theorem kernel_log_three :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 2))
                           (rsT_atanhQ_tail 40 (rsT_tq 2))))
           (Qmake 1098613%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. Qed.

(* Donor face (RosserSchoenfeld/RS12/KernelLogs.lean, line 41,
   namespace RS12Factorial): Real.log 5 is at most 1.609438.  The donor
   proof calls the same certified endpoint face at the point 5, the
   depth 20 and the rational endpoint 1609438/1000000.  On this
   surface the constructive log at the point 5 is the real layer
   reading of twice the artanh of the substitution value rsT_tq 4 of
   the kit leaf, the unit fraction (5 - 1) / (5 + 1) of the point 5,
   and the certified upper bracket of the per term carrier is twice
   the sum of the depth 40 partial sum rsT_atanhQ_sum 40 (rsT_tq 4)
   and the certified geometric tail rsT_atanhQ_tail 40 (rsT_tq 4), in
   the same reading as the point 3 face above.  The face below pins
   that bracket below the donor endpoint by the kernel computation on
   exact rationals; upstream face not consumed; the real logarithm
   reading is annotation in the convention of the kit leaf. *)
Theorem kernel_log_five :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 4))
                           (rsT_atanhQ_tail 40 (rsT_tq 4))))
           (Qmake 1609438%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. Qed.

(* Donor face (RosserSchoenfeld/RS12/KernelLogs.lean, line 50,
   namespace RS12Factorial): Real.log 7 is at most 1.945911.  The donor
   proof calls the same certified endpoint face at the point 7, the
   depth 20 and the rational endpoint 1945911/1000000.  On this
   surface the constructive log at the point 7 is the real layer
   reading of twice the artanh of the substitution value rsT_tq 6 of
   the kit leaf, the unit fraction (7 - 1) / (7 + 1) of the point 7,
   and the certified upper bracket of the per term carrier is twice
   the sum of the depth 40 partial sum rsT_atanhQ_sum 40 (rsT_tq 6)
   and the certified geometric tail rsT_atanhQ_tail 40 (rsT_tq 6), in
   the same reading as the point 3 and point 5 faces above.  The face
   below pins that bracket below the donor endpoint by the kernel
   computation on exact rationals; upstream face not consumed; the
   real logarithm reading is annotation in the convention of the kit
   leaf. *)
Theorem kernel_log_seven :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 6))
                           (rsT_atanhQ_tail 40 (rsT_tq 6))))
           (Qmake 1945911%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. Qed.

(* Donor face (RosserSchoenfeld/RS12/KernelLogs.lean, line 59,
   namespace RS12Factorial): Real.log 11 is at most 2.397896.  The
   donor proof calls the same certified endpoint face at the point 11,
   the depth 20 and the rational endpoint 2397896/1000000.  On this
   surface the constructive log at the point 11 is the real layer
   reading of twice the artanh of the substitution value rsT_tq 10 of
   the kit leaf, the unit fraction (11 - 1) / (11 + 1) of the point
   11, and the certified upper bracket of the per term carrier is
   twice the sum of the depth 40 partial sum rsT_atanhQ_sum 40
   (rsT_tq 10) and the certified geometric tail rsT_atanhQ_tail 40
   (rsT_tq 10), in the same reading as the point 3, point 5 and point
   7 faces above.  The face below pins that bracket below the donor
   endpoint by the kernel computation on exact rationals; upstream
   face not consumed; the real logarithm reading is annotation in the
   convention of the kit leaf. *)
Theorem kernel_log_eleven :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 10))
                           (rsT_atanhQ_tail 40 (rsT_tq 10))))
           (Qmake 2397896%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. Qed.

(* Donor face (RosserSchoenfeld/RS12/KernelLogs.lean, line 68,
   namespace RS12Factorial): Real.log 13 is at most 2.564950.  The
   donor proof calls the same certified endpoint face at the point 13,
   the depth 20 and the rational endpoint 2564950/1000000.  On this
   surface the constructive log at the point 13 is the real layer
   reading of twice the artanh of the substitution value rsT_tq 12 of
   the kit leaf, the unit fraction (13 - 1) / (13 + 1) of the point
   13, and the certified upper bracket of the per term carrier is
   twice the sum of the depth 40 partial sum rsT_atanhQ_sum 40
   (rsT_tq 12) and the certified geometric tail rsT_atanhQ_tail 40
   (rsT_tq 12), in the same reading as the point 3 through point 11
   faces above.  The margin arithmetic precedes the design: the
   endpoint keeps a rational margin of about 6.4 times ten to the
   minus seven over the real logarithm, and the doubled certified
   tail at the depth 40 costs about 3.5 times ten to the minus seven
   of it, so the depth 40 bracket stays under the endpoint.  The face
   below pins that bracket below the donor endpoint by the kernel
   computation on exact rationals; upstream face not consumed; the
   real logarithm reading is annotation in the convention of the kit
   leaf. *)
Theorem kernel_log_thirteen :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 12))
                           (rsT_atanhQ_tail 40 (rsT_tq 12))))
           (Qmake 2564950%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. Qed.

(* ==================== the factorial slope bound ==================== *)

(* Donor face (RosserSchoenfeld/RS12/Constants.lean, line 301,
   namespace RS12Factorial): slope factorialWeights is at most 1.016.
   The donor slope of a table is the negated table sum of the entry
   weight divided by the scale times the logarithm of the entry index
   divided by the index (donor FactorialBound.lean line 6).  The donor
   proof expands the slope into a rational linear combination of the
   six prime logarithms (donor factorial_slope_expansion, Constants.
   lean lines 12 to 18, proven by the per entry splitting of the
   logarithm of a prime power product) and concludes by the rational
   arithmetic against the six kernel log bounds.  On this surface the
   expansion is carried by the p-adic exponent fold below: the
   coefficient of the logarithm of the prime p is the table fold of
   (- w_d) * a_p(d) / (d * 10^6), where a_p(d) is the exponent of p in
   the index d, a pure arithmetic quantity of the table.  The six
   pinning faces below certify, by the kernel computation on exact
   rationals, that the six table computed coefficients equal the six
   pinned expansion rationals of the donor expansion, the machine
   single source values of this leaf.  The deliverable face pins the
   rational linear combination of the six pinned endpoints, the Q
   endpoints of the six cast log faces of this leaf, below the donor
   wall 1016/1000, computed over the table coefficients themselves;
   upstream face not consumed.  The reading that the combination
   bounds the real layer slope is annotation: the real logarithm
   enters through its certified rational endpoints in the convention
   of the log faces above.  The companion order face composes the six
   cast log faces themselves: each certified bracket times its
   coefficient stays below the matching endpoint product, and the
   composed sum stays below the wall, so the face consumes the six
   roster log faces b2-27 through b2-32 in their statement form. *)

(* The p-adic exponent of the prime p in the index d, by the fuel
   recursion of the repeated division. *)
Fixpoint rsC_padic_f (fuel p d : nat) : nat :=
  match fuel with
  | 0 => 0
  | S f => if Nat.eqb (Nat.modulo d p) 0 then S (rsC_padic_f f p (d / p)) else 0
  end.

Definition rsC_padic (p d : nat) : nat := rsC_padic_f d p d.

(* The table coefficient of the logarithm of the prime p. *)
Definition rsC_coeff (p : nat) : Q :=
  fold_right (fun dw acc =>
                ((Qopp (snd dw)) * rsT_QofN (rsC_padic p (fst dw))
                 / (rsT_QofN (fst dw) * weightScale) + acc)%Q)
             0%Q factorialWeights.

(* The six pinned expansion coefficients of the donor expansion, each
   equal to its table computed coefficient. *)
Theorem rsC_coeff_two :
  rsTQeqT' (rsC_coeff 2%nat) (Qmake 545344013%Z 1407656250%positive).
Proof. vm_compute. apply id_refl. Qed.

Theorem rsC_coeff_three :
  rsTQeqT' (rsC_coeff 3%nat) (Qmake 373769261%Z 1601600000%positive).
Proof. vm_compute. apply id_refl. Qed.

Theorem rsC_coeff_five :
  rsTQeqT' (rsC_coeff 5%nat) (Qmake 7979349347%Z 72072000000%positive).
Proof. vm_compute. apply id_refl. Qed.

Theorem rsC_coeff_seven :
  rsTQeqT' (rsC_coeff 7%nat) (Qmake 341042921%Z 5148000000%positive).
Proof. vm_compute. apply id_refl. Qed.

Theorem rsC_coeff_eleven :
  rsTQeqT' (rsC_coeff 11%nat) (Qmake 616779211%Z 10920000000%positive).
Proof. vm_compute. apply id_refl. Qed.

Theorem rsC_coeff_thirteen :
  rsTQeqT' (rsC_coeff 13%nat) (Qmake 34588759%Z 1848000000%positive).
Proof. vm_compute. apply id_refl. Qed.

(* The pinned endpoints of the six cast log faces of this leaf. *)
Definition rsC_end_two : Q := Qmake 693148%Z 1000000%positive.
Definition rsC_end_three : Q := Qmake 1098613%Z 1000000%positive.
Definition rsC_end_five : Q := Qmake 1609438%Z 1000000%positive.
Definition rsC_end_seven : Q := Qmake 1945911%Z 1000000%positive.
Definition rsC_end_eleven : Q := Qmake 2397896%Z 1000000%positive.
Definition rsC_end_thirteen : Q := Qmake 2564950%Z 1000000%positive.

(* The pinned expansion of the donor: the six coefficients times the
   six endpoints. *)
Definition rsC_slope_exp : Q :=
  (Qmake 545344013%Z 1407656250%positive) * rsC_end_two
  + (Qmake 373769261%Z 1601600000%positive) * rsC_end_three
  + (Qmake 7979349347%Z 72072000000%positive) * rsC_end_five
  + (Qmake 341042921%Z 5148000000%positive) * rsC_end_seven
  + (Qmake 616779211%Z 10920000000%positive) * rsC_end_eleven
  + (Qmake 34588759%Z 1848000000%positive) * rsC_end_thirteen.

(* The companion order face: the certified brackets of the six cast
   log faces, weighted by the pinned coefficients, compose below the
   wall.  The proof consumes the six roster log faces b2-27 through
   b2-32 in their statement form, multiplies each order fact by its
   nonnegative coefficient, composes the sums, and closes against the
   wall by the kernel arithmetic. *)
Theorem rsC_slope_bracket_le :
  rsTQleT'
    (((rsT_ub 40 2 * Qmake 545344013%Z 1407656250%positive
       + Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 2))
                        (rsT_atanhQ_tail 40 (rsT_tq 2)))
         * Qmake 373769261%Z 1601600000%positive)
      + (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 4))
                        (rsT_atanhQ_tail 40 (rsT_tq 4)))
         * Qmake 7979349347%Z 72072000000%positive
        + Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 6))
                         (rsT_atanhQ_tail 40 (rsT_tq 6)))
          * Qmake 341042921%Z 5148000000%positive))
     + (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 10))
                       (rsT_atanhQ_tail 40 (rsT_tq 10)))
        * Qmake 616779211%Z 10920000000%positive
       + Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 12))
                        (rsT_atanhQ_tail 40 (rsT_tq 12)))
         * Qmake 34588759%Z 1848000000%positive))
    (Qmake 1016%Z 1000%positive).
Proof.
  apply rsT_le_imp_qleT.
  assert (H2 := rsT_qleT_imp_le _ _ kernel_log_two).
  assert (H3 := rsT_qleT_imp_le _ _ kernel_log_three).
  assert (H5 := rsT_qleT_imp_le _ _ kernel_log_five).
  assert (H7 := rsT_qleT_imp_le _ _ kernel_log_seven).
  assert (H11 := rsT_qleT_imp_le _ _ kernel_log_eleven).
  assert (H13 := rsT_qleT_imp_le _ _ kernel_log_thirteen).
  assert (Hc2 : (0 <= Qmake 545344013%Z 1407656250%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc3 : (0 <= Qmake 373769261%Z 1601600000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc5 : (0 <= Qmake 7979349347%Z 72072000000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc7 : (0 <= Qmake 341042921%Z 5148000000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc11 : (0 <= Qmake 616779211%Z 10920000000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc13 : (0 <= Qmake 34588759%Z 1848000000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (M2 : (rsT_ub 40 2 * Qmake 545344013%Z 1407656250%positive
                <= rsC_end_two * Qmake 545344013%Z 1407656250%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H2 Hc2).
  assert (M3 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 2))
                               (rsT_atanhQ_tail 40 (rsT_tq 2)))
                * Qmake 373769261%Z 1601600000%positive
                <= rsC_end_three * Qmake 373769261%Z 1601600000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H3 Hc3).
  assert (M5 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 4))
                               (rsT_atanhQ_tail 40 (rsT_tq 4)))
                * Qmake 7979349347%Z 72072000000%positive
                <= rsC_end_five * Qmake 7979349347%Z 72072000000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H5 Hc5).
  assert (M7 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 6))
                               (rsT_atanhQ_tail 40 (rsT_tq 6)))
                * Qmake 341042921%Z 5148000000%positive
                <= rsC_end_seven * Qmake 341042921%Z 5148000000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H7 Hc7).
  assert (M11 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 10))
                                (rsT_atanhQ_tail 40 (rsT_tq 10)))
                 * Qmake 616779211%Z 10920000000%positive
                 <= rsC_end_eleven * Qmake 616779211%Z 10920000000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H11 Hc11).
  assert (M13 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 12))
                                (rsT_atanhQ_tail 40 (rsT_tq 12)))
                 * Qmake 34588759%Z 1848000000%positive
                 <= rsC_end_thirteen * Qmake 34588759%Z 1848000000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H13 Hc13).
  assert (S23 := Qplus_le_compat _ _ _ _ M2 M3).
  assert (S57 := Qplus_le_compat _ _ _ _ M5 M7).
  assert (S1113 := Qplus_le_compat _ _ _ _ M11 M13).
  assert (S45 := Qplus_le_compat _ _ _ _ S23 S57).
  assert (Sall := Qplus_le_compat _ _ _ _ S45 S1113).
  assert (Hfin : (((rsC_end_two * Qmake 545344013%Z 1407656250%positive
                    + rsC_end_three * Qmake 373769261%Z 1601600000%positive)
                   + (rsC_end_five * Qmake 7979349347%Z 72072000000%positive
                      + rsC_end_seven * Qmake 341042921%Z 5148000000%positive))
                  + (rsC_end_eleven * Qmake 616779211%Z 10920000000%positive
                     + rsC_end_thirteen * Qmake 34588759%Z 1848000000%positive)
                  <= Qmake 1016%Z 1000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  exact (Qle_trans _ _ _ Sall Hfin).
Qed.

(* The deliverable face: the donor wall pins the table computed slope
   surrogate, the rational linear combination of the six pinned
   endpoints weighted by the table coefficients themselves. *)
Theorem factorial_slope_le :
  rsTQleT'
    ((rsC_coeff 2%nat * rsC_end_two + rsC_coeff 3%nat * rsC_end_three)
     + ((rsC_coeff 5%nat * rsC_end_five + rsC_coeff 7%nat * rsC_end_seven)
        + (rsC_coeff 11%nat * rsC_end_eleven
           + rsC_coeff 13%nat * rsC_end_thirteen)))
    (Qmake 1016%Z 1000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. Qed.

(* ==================== the absolute weight sum bound ==================== *)

(* Donor face (RosserSchoenfeld/RS12/Constants.lean, line 288,
   namespace RS12Factorial): weightAbsSum factorialWeights is at most
   the integer 170000000.  The donor absolute weight sum of a table is
   the table fold of the entry weight magnitudes (donor
   FactorialBound.lean line 11).  The donor proof is the kernel
   decision procedure on the fixed table.  On this surface the same
   fold travels as a rational: the entry magnitude is the numerator of
   the entry weight under the sign test, and the fold runs over the
   certificate table factorialWeights of the gated leaf
   cwb_rs_weighted (roster face b2-05).  The fold stays in the binary
   integer arithmetic of the numerators, so the kernel computation
   avoids the unary expansion of the order test.  The face below pins
   the fold below the donor integer 170000000 by the kernel
   computation on exact rationals; the computed fold of this leaf is
   the machine single source value 169132032. *)
Definition rsC_wabs (w : Q) : Z :=
  if Z.leb 0 (Qnum w) then Qnum w else Z.opp (Qnum w).

Definition rsC_weightAbsSumQ : Q :=
  fold_right (fun dw acc => (Qmake (rsC_wabs (snd dw)) 1%positive + acc)%Q)
             0%Q factorialWeights.

Theorem factorial_weight_abs_sum_le :
  rsTQleT' rsC_weightAbsSumQ (Qmake 170000000%Z 1%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. Qed.

(* ==================== the factorial majorant composition ==================== *)

(* Donor face (RosserSchoenfeld/RS12/FactorialUpper.lean, line 25,
   namespace RS12Factorial): for every real x above 500000, the
   weighted T sum of the scaled certificate table is at most 1.021
   times x.  The donor proof composes the weighted majorant harness
   (donor weighted_T_upper, the roster face b2-10) with four
   coefficient facts: the slope wall of the roster face b2-33, the
   nonpositive weight sum of the gated leaf cwb_rs_balanced, the
   absolute weight sum wall of the roster face b2-34, and the
   logarithm anchor log x at most 14 x / 500000, anchored at the
   computation log 500000 = 5 log 2 + 6 log 5 at most 14 through the
   kernel log faces of the roster b2-27 and b2-29.  On this surface
   the T fold at a real argument travels in the exponential bracket
   encoding of the kit leaf and is not consumed in statement form;
   the cast carries the coefficient algebra of the donor conclusion
   in the certified rational enclosure form of this leaf.  Two faces
   below.  The anchor face composes the point 2 and point 5 log faces
   of this leaf in statement form: five copies of the point 2 bracket
   plus six copies of the point 5 bracket, the certified log
   surrogate of the anchor point 500000, stay below the donor anchor
   14.  The deliverable face composes the slope face b2-33 and the
   absolute weight sum face b2-34 in statement form: the pinned
   expansion plus the absolute weight sum times the anchor quotient
   14 over 500000 stays below the donor wall 1.021; the real layer
   reading, that the T fold of the table at the point x above the
   anchor 500000 is at most 1.021 x, is annotation in the convention
   of this leaf; upstream face not consumed in statement form. *)
Theorem rsC_log_anchor_le :
  rsTQleT'
    (rsT_ub 40 2 * Qmake 5%Z 1%positive
     + Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 4))
                      (rsT_atanhQ_tail 40 (rsT_tq 4)))
       * Qmake 6%Z 1%positive)
    (Qmake 14%Z 1%positive).
Proof.
  apply rsT_le_imp_qleT.
  assert (H2 := rsT_qleT_imp_le _ _ kernel_log_two).
  assert (H5 := rsT_qleT_imp_le _ _ kernel_log_five).
  assert (Hc5 : (0 <= Qmake 5%Z 1%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc6 : (0 <= Qmake 6%Z 1%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (M2 := Qmult_le_compat_r _ _ _ H2 Hc5).
  assert (M5 := Qmult_le_compat_r _ _ _ H5 Hc6).
  assert (S := Qplus_le_compat _ _ _ _ M2 M5).
  assert (Hfin : (rsC_end_two * Qmake 5%Z 1%positive
                  + rsC_end_five * Qmake 6%Z 1%positive
                  <= Qmake 14%Z 1%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  exact (Qle_trans _ _ _ S Hfin).
Qed.

Theorem factorial_upper :
  rsTQleT'
    ((rsC_coeff 2%nat * rsC_end_two + rsC_coeff 3%nat * rsC_end_three)
     + ((rsC_coeff 5%nat * rsC_end_five + rsC_coeff 7%nat * rsC_end_seven)
        + (rsC_coeff 11%nat * rsC_end_eleven
           + rsC_coeff 13%nat * rsC_end_thirteen))
     + rsC_weightAbsSumQ
       * (Qmake 14%Z 1%positive / (weightScale * rsT_QofN 500000)))
    (Qmake 1021%Z 1000%positive).
Proof.
  apply rsT_le_imp_qleT.
  assert (Hs := rsT_qleT_imp_le _ _ factorial_slope_le).
  assert (Ha := rsT_qleT_imp_le _ _ factorial_weight_abs_sum_le).
  assert (HcF : (0 <= Qmake 14%Z 1%positive
                   / (weightScale * rsT_QofN 500000))%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (M := Qmult_le_compat_r _ _ _ Ha HcF).
  assert (S := Qplus_le_compat _ _ _ _ Hs M).
  assert (Hfin : (Qmake 1016%Z 1000%positive
                  + Qmake 170000000%Z 1%positive
                    * (Qmake 14%Z 1%positive
                       / (weightScale * rsT_QofN 500000))
                  <= Qmake 1021%Z 1000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  exact (Qle_trans _ _ _ S Hfin).
Qed.

(* ==================== the psi factorial recurrence ==================== *)

(* Donor face (RosserSchoenfeld/RS12/PsiRecurrence.lean, line 33,
   namespace RS12Factorial): for every real x above 500000, psi x is at
   most 1.021 x plus psi (x / 60).  The donor proof applies the
   harness psi_diff_le_weighted at a := 60 with the everywhere
   nonnegativity of the scaled E face (the roster face b2-25) and its
   block value at least one on the interval from 1 to 60 (the roster
   face b2-26), then bounds the weighted T sum by the donor wall
   through the roster face b2-35.  On this surface psi travels in the
   exponential carrier of the kit leaf: psi x is the Lambda product
   over the running range seq 1 x, and the recurrence content is the
   kept range factor inequality of the harness.  The face below is the
   three component package of the donor assembly, every component
   carried by Set.  The first component is the harness instance at the
   certificate table: the nat weight rsC_nu carries the table
   numerator at each index and zero off the table, the negative part
   is the zero weight, the scale is one, the period is 60, and the
   support is the full period 360360; its E side hypotheses hold in
   the nat carrier of the harness, the everywhere hypothesis by the
   zero weight equation E_zero of the kit, and the block hypothesis by
   the index one anchor rsC_nu 1 = 1000000 of the certificate table
   (the machine value of the b2-05 table entry at the index 1), so the
   kept range Lambda product stays below the unscaled T product.  The
   second component is the donor wall of this leaf, the conclusion of
   the roster face b2-35.  The third component is the scaled E side
   witness of the harness at the block point 30: the two roster faces
   b2-25 and b2-26 instantiated at the point 30 of the interval from 1
   to 60, the scaled twins of the nat block hypothesis discharged in
   the first component. *)

(* The nat weight function of the certificate table: the numerator of
   the table entry at the index m, and zero off the table. *)
Definition rsC_nu (m : nat) : nat :=
  Z.to_nat (Qnum (weightAt factorialWeights m)).

(* The index one anchor: the fold of the nat weights over any support
   above zero carries at least the index one term nu 1 * y, since each
   support step of E adds a nonnegative nat term. *)
Lemma rec60_E_ge_anchor : forall nu b y, (1 <= b)%nat -> (1 <= y)%nat ->
  rsTnatLeT (nu 1 * y) (E nu b y).
Proof.
  intros nu b y Hb Hy. apply rsTnatLeT_of_le.
  assert (Hbase : (nu 1 * y <= E nu 1 y)%nat).
  { pose proof (E_step nu 0%nat y) as Hs.
    rewrite E_0, Nat.div_1_r in Hs. lia. }
  assert (Hmono : forall k, (1 <= k)%nat -> (k <= b)%nat ->
            (E nu 1 y <= E nu k y)%nat).
  { intros k Hk Hkb. induction k as [| k IH].
    - lia.
    - pose proof (E_step nu k y) as Hs.
      destruct (Nat.eq_dec k 0%nat) as [H0 | H0].
      + subst k. rewrite E_0, Nat.div_1_r in Hs. lia.
      + assert (IHa : (E nu 1 y <= E nu k y)%nat) by (apply IH; lia).
        lia. }
  apply (Nat.le_trans (nu 1 * y) (E nu 1 y) (E nu b y)).
  - exact Hbase.
  - apply (Hmono b Hb (Nat.le_refl b)).
Qed.

Theorem psi_factorial_recurrence :
  forall x : nat,
    rsTnatLeT 500000 x ->
    prod
      (rsTnatLeT
         (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60))))
         (rsTL_prod (map (fun m => Nat.pow (T (x / m)) (rsC_nu m))
                         (seq 1 360360))))
      (prod
         (rsTQleT'
            ((rsC_coeff 2%nat * rsC_end_two
              + rsC_coeff 3%nat * rsC_end_three)
             + ((rsC_coeff 5%nat * rsC_end_five
                 + rsC_coeff 7%nat * rsC_end_seven)
                + (rsC_coeff 11%nat * rsC_end_eleven
                   + rsC_coeff 13%nat * rsC_end_thirteen))
             + rsC_weightAbsSumQ
               * (Qmake 14%Z 1%positive
                  / (weightScale * rsT_QofN 500000)))
            (Qmake 1021%Z 1000%positive))
         (prod
            (rsTQleT' 0%Q
               (fold_right (fun dw acc =>
                              (snd dw * rsT_QofN (30 / fst dw) + acc)%Q)
                           0%Q (realWeights factorialWeights)))
            (rsTQleT' 1%Q
               (fold_right (fun dw acc =>
                              (snd dw * rsT_QofN (30 / fst dw) + acc)%Q)
                           0%Q (realWeights factorialWeights))))).
Proof.
  intros x Hx.
  split.
  - assert (Hh : rsTnatLeT
           (Nat.pow (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60)))) 1
            * rsTL_prod (map (fun m : nat => Nat.pow (T (x / m)) 0%nat)
                            (seq 1 360360)))
           (rsTL_prod (map (fun m => Nat.pow (T (x / m)) (rsC_nu m))
                           (seq 1 360360)))).
    { apply (psi_diff_le_weighted rsC_nu (fun _ : nat => 0%nat) 1 60 360360 x).
      - apply rsTnatLeT_of_le. lia.
      - apply rsTnatLeT_of_le. lia.
      - apply rsTnatLeT_of_le.
        assert (Hle : (1 <= 500000)%nat)
          by (apply (proj1 (Nat.leb_le 1 500000)); vm_compute; reflexivity).
        apply (rsTnatLeT_imp_le 500000 x) in Hx. lia.
      - intros y. apply rsTnatLeT_of_le. rewrite E_zero. apply Nat.le_0_l.
      - intros y Hy1 Hy2. apply rsTnatLeT_of_le.
        apply (rsTnatLeT_imp_le 1 y) in Hy1.
        rewrite E_zero.
        assert (Hone : rsTnatLeT 1 (rsC_nu 1)).
        { apply rsTnatLeT_of_le.
          apply (proj1 (Nat.leb_le 1 (rsC_nu 1))).
          vm_compute. reflexivity. }
        pose proof (rec60_E_ge_anchor rsC_nu 360360 y
                      ltac:(apply (proj1 (Nat.leb_le 1 360360));
                            vm_compute; reflexivity)
                      ltac:(lia)) as Hge.
        apply (Nat.le_trans (1 + 0)%nat y (E rsC_nu 360360 y)).
        * exact Hy1.
        * apply (Nat.le_trans y (rsC_nu 1 * y) (E rsC_nu 360360 y)).
          + apply (Nat.le_trans y (1 * y) (rsC_nu 1 * y)).
            -- exact (Nat.eq_le_incl y (1 * y) (eq_sym (Nat.mul_1_l y))).
            -- exact (Nat.mul_le_mono_r 1 (rsC_nu 1) y
                        (rsTnatLeT_imp_le 1 (rsC_nu 1) Hone)).
          + exact (rsTnatLeT_imp_le _ _ Hge). }
    assert (H1 : rsTL_prod
                   (map (fun m : nat => Nat.pow (T (x / m)) 0%nat)
                        (seq 1 360360)) = 1%nat).
    { apply rsTL_prod_map_ones. intros m Hm. apply Nat.pow_0_r. }
    rewrite Nat.pow_1_r, H1, Nat.mul_1_r in Hh. exact Hh.
  - split.
    + exact factorial_upper.
    + split.
      * exact (factorial_E_nonneg 30).
      * exact (factorial_E_first 30
                 (rsTnatLeT_of_le 1 30 ltac:(lia))
                 (rsTnatLtT_of_lt 30 60 ltac:(lia))).
Qed.

(* The zero-assumption account of the milestone faces. *)
Print Assumptions factorial_E_nonneg.
Print Assumptions factorial_E_first.
Print Assumptions kernel_log_two.
Print Assumptions kernel_log_three.
Print Assumptions kernel_log_five.
Print Assumptions kernel_log_seven.
Print Assumptions kernel_log_eleven.
Print Assumptions kernel_log_thirteen.
Print Assumptions rsC_coeff_two.
Print Assumptions rsC_coeff_three.
Print Assumptions rsC_coeff_five.
Print Assumptions rsC_coeff_seven.
Print Assumptions rsC_coeff_eleven.
Print Assumptions rsC_coeff_thirteen.
Print Assumptions rsC_slope_bracket_le.
Print Assumptions factorial_slope_le.
Print Assumptions factorial_weight_abs_sum_le.
Print Assumptions rsC_log_anchor_le.
Print Assumptions factorial_upper.
Print Assumptions psi_factorial_recurrence.
Print Assumptions rec60_qle_transport.
