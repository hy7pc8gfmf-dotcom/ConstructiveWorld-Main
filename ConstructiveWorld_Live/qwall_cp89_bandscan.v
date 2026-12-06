(* ===================================================================== *)
(* File.         qwall_cp89_bandscan.v                                   *)
(* Mission.      Leaf L2 of the qwall_cp89 split: the finite band scan   *)
(*               over [121, 3000], premise-free.  The running lcm is     *)
(*               one shared N accumulator with a remainder-reduced gcd   *)
(*               fold; qw_band_point lifts the four 720-point            *)
(*               vm_compute chunk certificates to the full band.         *)
(* Dependencies. Stdlib PeanoNat, Arith, Lia, NArith, ZArith, List;      *)
(*               cp89_lcm_kit_leaf_lcm (lcm_upto, lcm_upto_succ);        *)
(*               qwall_cp89_pins (leaf order only, no name used).        *)
(* References.   qwall_cp89.v Section 2 (retired);                       *)
(*               cp89_lcm_kit_leaf_lcm.v:465,522 (lcm_upto fold).        *)
(* Constructivity. pure constructive; nat and N; the comparison is       *)
(*                carried by the boolean N.leb; no Reals and no          *)
(*                classical principles; each chunk certificate is one    *)
(*                kernel-checked vm_compute decision.                    *)
(* Build.        coqc -native-compiler no -bytecode-compiler yes -q,     *)
(*               passing -Q <root> with the empty logical prefix for     *)
(*               each root: ., ../tailchain-*,                           *)
(*               ../confluence-base-*/zero-axiom-leaves,                 *)
(*               ../confluence-base-*/shared-leaf, ../s6-*,              *)
(*               ../tailchain-*/p2leaves, kit/kit (shell globs, one      *)
(*               directory each), then this file.                        *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Arith Lia NArith ZArith.
From Stdlib Require Import List.

Require Import qwall_cp89_pins.
Require Import cp89_lcm_kit_leaf_lcm.

Local Open Scope nat_scope.

(* ===================================================================== *)
(* Section 2. The finite band [121, 3000], premise-free.  The scan       *)
(* carries the running lcm as one shared N accumulator: a single         *)
(* fold_left step per grid point adds the four new factors 4n+1..4n+4    *)
(* exactly once, so no quantity is recomputed per point.  Each fold      *)
(* step multiplies by j / gcd (a mod j) j (the remainder-reduced gcd,    *)
(* N.gcd_mod), so the per-step gcd cost is O(bits j) instead of the      *)
(* O(bits acc) binary-gcd iteration bound of Pos.gcdn.                   *)
(* ===================================================================== *)

(* The binary gcd reduced through the remainder first: gcd (a mod j) j   *)
(* equals gcd a j whenever j is positive.                                *)
Local Lemma qw_gcd_mod_small : forall a j : N, (0 < j)%N ->
  N.gcd (N.modulo a j) j = N.gcd a j.
Proof.
  intros a j Hj.
  rewrite (N.gcd_comm a j).
  apply N.gcd_mod. lia.
Qed.

(* The lcm step in its definitional mul-div form with the reduced gcd.   *)
Local Lemma qw_lcm_step_cheap : forall a j : N, (0 < j)%N ->
  N.lcm a j = N.mul a (N.div j (N.gcd (N.modulo a j) j)).
Proof.
  intros a j Hj.
  unfold N.lcm.
  f_equal. f_equal. symmetry. apply qw_gcd_mod_small. exact Hj.
Qed.

(* The fold step shared by the scan and its spec.                        *)
Definition qw_lcm_step (a : N) (j : nat) : N :=
  N.mul a (N.div (N.of_nat j)
                 (N.gcd (N.modulo a (N.of_nat j)) (N.of_nat j))).

Local Lemma qw_lcm_step_is_lcm : forall (a : N) (j : nat), (0 < j)%nat ->
  qw_lcm_step a j = N.lcm a (N.of_nat j).
Proof.
  intros a j Hj.
  destruct j as [| j']. lia.
  unfold qw_lcm_step. cbn [N.of_nat].
  symmetry. apply qw_lcm_step_cheap. lia.
Qed.

(* The seed builder mirrors the lcm_upto fold structure with the         *)
(* remainder-reduced step, so the vm_compute chunk certificates never    *)
(* evaluate the kit's binary-gcd fold at the 3364..9124 seeds.           *)
Fixpoint qw_lcm_build (m : nat) : N :=
  match m with
  | 0 => 1%N
  | S k => qw_lcm_step (qw_lcm_build k) (S k)
  end.

Local Lemma qw_lcm_build_eq : forall m : nat,
  qw_lcm_build m = lcm_upto (N.of_nat m).
Proof.
  induction m as [| k IH].
  - reflexivity.
  - cbn [qw_lcm_build].
    rewrite IH.
    rewrite (qw_lcm_step_is_lcm (lcm_upto (N.of_nat k)) (S k) ltac:(lia)).
    replace (N.of_nat (S k)) with (N.succ (N.of_nat k)) by lia.
    rewrite lcm_upto_succ. reflexivity.
Qed.

Fixpoint qw_bandscan (k n : nat) (acc : N) : bool :=
  match k with
  | 0 => true
  | S k' =>
      andb (N.leb acc (N.pow 65 (N.of_nat n)))
           (qw_bandscan k' (S n)
              (fold_left qw_lcm_step
                         ((4 * n + 1) :: (4 * n + 2) :: (4 * n + 3)
                                     :: (4 * n + 4) :: nil) acc))
  end.

Local Lemma qw_band_step4 : forall (n : nat) (acc : N),
  acc = lcm_upto (N.of_nat (4 * n)) ->
  fold_left qw_lcm_step
            ((4 * n + 1) :: (4 * n + 2) :: (4 * n + 3) :: (4 * n + 4) :: nil)
            acc
  = lcm_upto (N.of_nat (4 * S n)).
Proof.
  intros n acc Hacc.
  replace (4 * S n) with (4 * n + 4) by lia.
  cbn [fold_left].
  rewrite !qw_lcm_step_is_lcm by lia.
  rewrite Hacc.
  (* successor-peeling chain: each replaced pattern is syntactically unique *)
  replace (N.of_nat (4 * n + 4)) with (N.succ (N.of_nat (4 * n + 3))) by lia.
  rewrite lcm_upto_succ.
  apply (f_equal2 N.lcm); [ | reflexivity ].
  replace (N.of_nat (4 * n + 3)) with (N.succ (N.of_nat (4 * n + 2))) by lia.
  rewrite lcm_upto_succ.
  apply (f_equal2 N.lcm); [ | reflexivity ].
  replace (N.of_nat (4 * n + 2)) with (N.succ (N.of_nat (4 * n + 1))) by lia.
  rewrite lcm_upto_succ.
  apply (f_equal2 N.lcm); [ | reflexivity ].
  replace (N.of_nat (4 * n + 1)) with (N.succ (N.of_nat (4 * n))) by lia.
  rewrite lcm_upto_succ.
  reflexivity.
Qed.

Local Lemma qw_bandscan_spec :
  forall (k n : nat) (acc : N),
  acc = lcm_upto (N.of_nat (4 * n)) ->
  qw_bandscan k n acc
  = forallb (fun j : nat => N.leb (lcm_upto (N.of_nat (4 * j)))
                                  (N.pow 65 (N.of_nat j)))
            (seq n k).
Proof.
  induction k as [| k IH]; intros n acc Hacc.
  - reflexivity.
  - cbn [qw_bandscan seq forallb].
    rewrite <- Hacc.
    f_equal.
    rewrite (IH (S n)
               (fold_left qw_lcm_step
                          ((4 * n + 1) :: (4 * n + 2) :: (4 * n + 3)
                                      :: (4 * n + 4) :: nil) acc)
               (qw_band_step4 n acc Hacc)).
    reflexivity.
Qed.

(* the four chunk faces: one kernel decision over 720 points each,       *)
(* seeded with qw_lcm_build at the chunk start (equal to the kit fold    *)
(* value by qw_lcm_build_eq, so the spec instantiates unchanged).        *)
Local Lemma qw_band_chunk1 :
  qw_bandscan 720 121 (qw_lcm_build 484) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma qw_band_chunk2 :
  qw_bandscan 720 841 (qw_lcm_build 3364) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma qw_band_chunk3 :
  qw_bandscan 720 1561 (qw_lcm_build 6244) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma qw_band_chunk4 :
  qw_bandscan 720 2281 (qw_lcm_build 9124) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma qw_band_chunk1_true :
  forallb (fun j : nat => N.leb (lcm_upto (N.of_nat (4 * j)))
                                (N.pow 65 (N.of_nat j)))
          (seq 121 720) = true.
Proof.
  assert (Hs := qw_bandscan_spec 720 121 (qw_lcm_build 484) (qw_lcm_build_eq 484)).
  rewrite <- Hs. exact qw_band_chunk1.
Qed.

Local Lemma qw_band_chunk2_true :
  forallb (fun j : nat => N.leb (lcm_upto (N.of_nat (4 * j)))
                                (N.pow 65 (N.of_nat j)))
          (seq 841 720) = true.
Proof.
  assert (Hs := qw_bandscan_spec 720 841 (qw_lcm_build 3364) (qw_lcm_build_eq 3364)).
  rewrite <- Hs. exact qw_band_chunk2.
Qed.

Local Lemma qw_band_chunk3_true :
  forallb (fun j : nat => N.leb (lcm_upto (N.of_nat (4 * j)))
                                (N.pow 65 (N.of_nat j)))
          (seq 1561 720) = true.
Proof.
  assert (Hs := qw_bandscan_spec 720 1561 (qw_lcm_build 6244) (qw_lcm_build_eq 6244)).
  rewrite <- Hs. exact qw_band_chunk3.
Qed.

Local Lemma qw_band_chunk4_true :
  forallb (fun j : nat => N.leb (lcm_upto (N.of_nat (4 * j)))
                                (N.pow 65 (N.of_nat j)))
          (seq 2281 720) = true.
Proof.
  assert (Hs := qw_bandscan_spec 720 2281 (qw_lcm_build 9124) (qw_lcm_build_eq 9124)).
  rewrite <- Hs. exact qw_band_chunk4.
Qed.

Local Lemma qw_band_point_1 : forall n : nat,
  121 <= n -> n < 841 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  apply (proj1 (forallb_forall _ (seq 121 720)) qw_band_chunk1_true n).
  apply in_seq. lia.
Qed.

Local Lemma qw_band_point_2 : forall n : nat,
  841 <= n -> n < 1561 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  apply (proj1 (forallb_forall _ (seq 841 720)) qw_band_chunk2_true n).
  apply in_seq. lia.
Qed.

Local Lemma qw_band_point_3 : forall n : nat,
  1561 <= n -> n < 2281 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  apply (proj1 (forallb_forall _ (seq 1561 720)) qw_band_chunk3_true n).
  apply in_seq. lia.
Qed.

Local Lemma qw_band_point_4 : forall n : nat,
  2281 <= n -> n < 3001 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  apply (proj1 (forallb_forall _ (seq 2281 720)) qw_band_chunk4_true n).
  apply in_seq. lia.
Qed.

Lemma qw_band_point : forall n : nat,
  121 <= n -> n <= 3000 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.le_gt_cases n 840) as [Hc | Hc].
  - exact (qw_band_point_1 n Hlo ltac:(lia)).
  - destruct (Nat.le_gt_cases n 1560) as [Hc2 | Hc2].
    + exact (qw_band_point_2 n ltac:(lia) ltac:(lia)).
    + destruct (Nat.le_gt_cases n 2280) as [Hc3 | Hc3].
      * exact (qw_band_point_3 n ltac:(lia) ltac:(lia)).
      * exact (qw_band_point_4 n ltac:(lia) ltac:(lia)).
Qed.

(* ==================== the assumption audit ==================== *)

Print Assumptions qw_band_point.
