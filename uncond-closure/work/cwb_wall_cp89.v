(* ===================================================================== *)
(* File name: cwb_wall_cp89.v                                            *)
(* Mission: Track 1 wall module slot, rewritten from scratch per the     *)
(*   ZERO-AXIOM casting standard (the earlier same-slot file cp89_wall.v  *)
(*   imported Stdlib Reals and carried hypothesis-parameterized faces;    *)
(*   both are banned by the upgraded standard, so nothing was patched    *)
(*   from it).  DELIVERY STATUS, registered up front: the wall face      *)
(*   wall_S_cp89 itself is NOT cast in this revision.  The pure nat      *)
(*   wall statement, for all n >= 3001, lcm(1..4n) * (10^10)^n <=        *)
(*   649999998767^n, is carried below as the Set-valued statement        *)
(*   family wall_S_cp89_form, deliberately left unasserted, because its  *)
(*   only known closing route is not closed at birth:                    *)
(*   (a) the analytic tail (x >= 10^5, i.e. n >= 25000) of the CP1989    *)
(*       (2.41) upper bound walks tlT_theorem2 + tlC_corollary1 (both    *)
(*       cast zero-axiom in tailchain-20261125, coqchk-green per         *)
(*       _baseline_coqchk_20261126.md), but those faces take the        *)
(*       Stirling main term (2.8) as an explicit lemma parameter        *)
(*       (tlS_hyp_stirling); the main-term ticket R3 (Wallis-product     *)
(*       route) is registered open in tailchain-contract-20261125.md;   *)
(*   (b) the concrete-instance driver that instantiates Theorem 2 with   *)
(*       the bracket families and stitches the finite segment            *)
(*       [114,100000) (cast, unconditional: psi_upper_finite_segment in  *)
(*       s6-20261125/cp89c_s6_leaf_fseg_upper.v, covering the wall       *)
(*       sub-range 3001 <= n < 25000) to the analytic tail has no        *)
(*       consumer file anywhere in the sandbox (grep-verified).          *)
(*   Emitting the wall today would require either a hypothesis-only      *)
(*   statement or a range-weakened statement; both are banned by the     *)
(*   casting standard (rules 6 and 7), so the canonical name wall_S_cp89 *)
(*   is not squatted and the closed faces below are what this module     *)
(*   delivers.  Every face that IS stated here is complete, closed at    *)
(*   birth, and audited by the Print Assumptions block at the end.       *)
(*   Content: (1) the Set-carried comparison carrier and the lcm fold,   *)
(*   copied with their dependency closure from the tree module           *)
(*   HansonLcm.v (pure Stdlib); (2) the pure nat base-swap transport,    *)
(*   the machine fact that from lcm(1..4n) <= 64^n the wall statement    *)
(*   follows by nat algebra alone, with the constant 649999998767        *)
(*   represented symbolically as 65 * 10^10 - 1233 (never evaluated in   *)
(*   unary nat) and pinned to the literal at Q grain; (3) the certified  *)
(*   rational enclosure face for the base-swap confluence constant,      *)
(*   54/13 < 6 * ln2_lo + 2*atanhQ_sum(6, t1) at                         *)
(*   t1 = 9999998767/1289999998767:  the anchor is the exact split       *)
(*   ln(D) = 6*ln 2 + ln(D/64) at D = 649999998767/10^10, where the kit  *)
(*   carrier ln2_lo is the certified K = 40 Mercator under-approximation *)
(*   of ln 2 and the atanh position t1 = (D/64 - 1)/(D/64 + 1) reads     *)
(*   ln(D/64) through the two-term identity; the kernel comparison      *)
(*   stays below five hundred digits throughout (join margin 0.0205;    *)
(*   bracket remainder below 6e-29).  The real-layer gluing faces that  *)
(*   consume these Q certificates (ln_mul/ln_pow additivity and the two  *)
(*   series-validity bridges of the constructive Cauchy layer) are part  *)
(*   of the remaining wall assembly and are registered as such.          *)
(* Statement inventory: Definitions hl_id, hl_le_t, hl_lcm_upto,          *)
(*   wallcp89_B, wallcp89_M, wallcp89_Dq, wallcp89_Rq, wall_S_cp89_form. *)
(*   Lemmas: hl_id_eq, hl_le_to_le_t, hl_le_t_to_le, wallcp89_pow10_4,   *)
(*   wallcp89_B_ge_2466, wallcp89_M_pos, wallcp89_pin_64B_le_M,          *)
(*   wallcp89_mul_pow_distr, wallcp89_swap_transport, wallcp89_Mq_pin,   *)
(*   wallcp89_Rq_bounds, wallcp89_Rq_semantics,                          *)
(*   wallcp89_lnD_lb_gt_54_13, wallcp89_Rq_tail_pos.  No statement-level *)
(*   Prop declaration; all statement conclusions are carried by Set      *)
(*   (hl_le_t, QeqT, QleT', QltT, products).                             *)
(* Dependencies: Stdlib QArith.QArith, ZArith, Arith, Lia; cwb_cp89_lnkit *)
(*   (compiled in this sandbox world: order carriers QltT/QleT'/QeqT,    *)
(*   Id, id_refl, ln2_lo with its pin, the atanh bracket carriers        *)
(*   atanhQ_sum/atanhQ_tail and their positivity faces; zero-axiom, no   *)
(*   Reals anywhere on it).  The section 1 carriers are verbatim copies  *)
(*   from ConstructiveWorld_Live/HansonLcm.v (pure Stdlib Arith), per    *)
(*   the copy-with-closure casting rule.                                 *)
(* Build form: coqc -native-compiler no -q -Q <workdir> "" cwb_wall_cp89.v *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.

Require Import cwb_cp89_lnkit.

(* the ln kit opens Q_scope at its file level; the nat sections below pin *)
(* the nat reading of the order notation explicitly, in the tree's own    *)
(* convention (piu_zz_pnt_psi.v line 37)                                  *)
Local Open Scope nat_scope.

(* ===================================================================== *)
(* Section 1. Set-carried comparison carrier and lcm fold (verbatim      *)
(* copies from the tree module HansonLcm.v, dependency closure: pure     *)
(* Stdlib).                                                              *)
(* ===================================================================== *)

Inductive hl_id {A : Set} (x : A) : A -> Set :=
  hl_idrefl : hl_id x x.

Lemma hl_id_eq : forall (A : Set) (x y : A), hl_id x y -> x = y.
Proof. intros A x y H. induction H. reflexivity. Qed.

Definition hl_le_t (a b : nat) : Set := hl_id (Nat.leb a b) true.

Lemma hl_le_to_le_t : forall a b : nat, a <= b -> hl_le_t a b.
Proof.
  intros a b H. apply Nat.leb_le in H. unfold hl_le_t. rewrite H.
  exact (hl_idrefl true).
Qed.

Lemma hl_le_t_to_le : forall a b : nat, hl_le_t a b -> a <= b.
Proof.
  intros a b H. apply Nat.leb_le. unfold hl_le_t in H.
  exact (hl_id_eq _ _ _ H).
Qed.

(* the lcm fold: hl_lcm_upto n = lcm(1, 2, ..., n), with hl_lcm_upto 0 = 1 *)
Fixpoint hl_lcm_upto (n : nat) : nat :=
  match n with
  | O => 1
  | S m => Nat.lcm (hl_lcm_upto m) (S m)
  end.

(* ===================================================================== *)
(* Section 2. The wall constants at nat grain.  The right-hand base      *)
(* 649999998767 is carried symbolically as 65 * 10^10 - 1233; neither    *)
(* 10^10 nor 649999998767 is ever evaluated in unary nat.  All order     *)
(* reasoning below is done against the small pinned bound 2466.          *)
(* ===================================================================== *)

Definition wallcp89_B : nat := Nat.pow 10 10.

Definition wallcp89_M : nat := 65 * wallcp89_B - 1233.

(* small-computation pins.  Nat numerals of five digits or more are      *)
(* abstracted by the elaborator, so every order fact touching a large    *)
(* nat value is graded through the boolean carrier and closed by kernel  *)
(* computation; the arithmetic lemmas only see the small pin 2466.       *)
Lemma wallcp89_pow10_4 : (Nat.pow 10 4 = 10000)%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma wallcp89_B_ge_2466 : (2466 <= wallcp89_B)%nat.
Proof.
  unfold wallcp89_B.
  apply Nat.le_trans with (Nat.pow 10 5).
  - apply Nat.leb_le. vm_compute. reflexivity.
  - apply Nat.pow_le_mono_r; lia.
Qed.

Lemma wallcp89_M_pos : (0 < wallcp89_M)%nat.
Proof.
  unfold wallcp89_M. pose proof wallcp89_B_ge_2466. lia.
Qed.

(* 64 * 10^10 = 640000000000 <= 649999998767, read through the symbolic  *)
(* carrier: 64 * B <= 65 * B - 1233 holds exactly when 1233 <= B.        *)
Lemma wallcp89_pin_64B_le_M : (64 * wallcp89_B <= wallcp89_M)%nat.
Proof.
  unfold wallcp89_M. pose proof wallcp89_B_ge_2466. lia.
Qed.

(* ===================================================================== *)
(* Section 3. The pure nat base-swap transport: the wall statement       *)
(* follows from lcm(1..4n) <= 64^n by nat algebra alone.  This is the    *)
(* machine face the remaining analytic route will instantiate.          *)
(* ===================================================================== *)

Lemma wallcp89_mul_pow_distr : forall x y n : nat,
  Nat.pow x n * Nat.pow y n = Nat.pow (x * y) n.
Proof.
  induction n as [| n IH]; cbn [Nat.pow].
  - reflexivity.
  - rewrite <- IH. ring.
Qed.

Lemma wallcp89_swap_transport : forall n : nat,
  hl_le_t (hl_lcm_upto (4 * n)) (Nat.pow 64 n) ->
  hl_le_t (hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n) (Nat.pow wallcp89_M n).
Proof.
  intros n H.
  apply hl_le_to_le_t.
  apply Nat.le_trans with (Nat.pow 64 n * Nat.pow wallcp89_B n).
  - apply Nat.mul_le_mono_r. exact (hl_le_t_to_le _ _ H).
  - rewrite (wallcp89_mul_pow_distr 64 wallcp89_B n).
    apply Nat.pow_le_mono_l.
    exact wallcp89_pin_64B_le_M.
Qed.

(* the wall statement family itself, Set-carried, deliberately left      *)
(* unasserted: see the delivery status in the header.  The canonical     *)
(* face name wall_S_cp89 stays unused until its closing route is closed  *)
(* at birth.                                                             *)
Definition wall_S_cp89_form : Set :=
  forall n : nat, 3001 <= n ->
    hl_le_t (hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n) (Nat.pow wallcp89_M n).

(* ===================================================================== *)
(* Section 4. The base-swap confluence constant face at certified       *)
(* rational-enclosure grain.  Real-layer reading: 54/13 < ln(D) at       *)
(* D = 649999998767/10^10, certified through the exact split             *)
(* ln(D) = 6*ln 2 + ln(D/64):  the ln 2 leg is the kit's certified       *)
(* Mercator under-approximation literal ln2_lo (K = 40 pin), the second  *)
(* leg is the all-positive atanh series at t1 = (D/64 - 1)/(D/64 + 1),   *)
(* and the join is a single small kernel comparison (margin 0.0205;      *)
(* bracket remainder below 6e-29).  No real number is formed; the real-  *)
(* layer consumption shape is registered in the header.                  *)
(* ===================================================================== *)

Local Open Scope Q_scope.

Definition wallcp89_Dq : Q := (649999998767 # 10000000000)%Q.

Definition wallcp89_Rq : Q := (9999998767 # 1289999998767)%Q.

(* the bracket position is in the unit interval *)
Lemma wallcp89_Rq_bounds : QleT' 0 wallcp89_Rq * QltT wallcp89_Rq 1.
Proof. split; vm_compute; apply id_refl. Qed.

(* semantic pin: the atanh position reads exactly the wall base over 64  *)
(* (1 + t1)/(1 - t1) = D/64                                             *)
Lemma wallcp89_Rq_semantics :
  QeqT ((1 + wallcp89_Rq) / (1 - wallcp89_Rq)) (wallcp89_Dq / 64).
Proof. vm_compute. apply id_refl. Qed.

(* the symbolic-carrier identity pinned at Q grain: 65 * 10^10 - 1233   *)
(* equals the wall literal 649999998767                                 *)
Lemma wallcp89_Mq_pin : QeqT ((65 * 10 ^ 10 - 1233)%Z # 1)%Q (649999998767 # 1)%Q.
Proof. vm_compute. apply id_refl. Qed.

(* the certified constant face: 54/13 is below the split anchor         *)
(* 6 * ln2_lo + 2 * atanhQ_sum(6, t1), both legs certified              *)
(* under-approximations of the respective real-layer values             *)
(* (ln 2 and ln(D/64)), so the real-layer reading is 54/13 < ln D       *)
(* with the strict inequality surviving at the join.                    *)
Lemma wallcp89_lnD_lb_gt_54_13 :
  QltT (54 # 13)%Q
       (6 * ln2_lo + (atanhQ_sum 6 wallcp89_Rq + atanhQ_sum 6 wallcp89_Rq)).
Proof. vm_compute. apply id_refl. Qed.

(* the certified remainder literal of the K = 6 bracket stays           *)
(* nonnegative, so the enclosure interval is carried at both ends       *)
Lemma wallcp89_Rq_tail_pos : QleT' 0 (atanhQ_tail 6 wallcp89_Rq).
Proof.
  apply cp89_atanhQ_tail_pos.
  - exact (fst wallcp89_Rq_bounds).
  - exact (snd wallcp89_Rq_bounds).
Qed.

Local Close Scope Q_scope.

(* ===================================================================== *)
(* Section 5. Assumption audit: every face cast by this module.         *)
(* ===================================================================== *)

Print Assumptions hl_id_eq.
Print Assumptions hl_le_to_le_t.
Print Assumptions hl_le_t_to_le.
Print Assumptions wallcp89_pow10_4.
Print Assumptions wallcp89_B_ge_2466.
Print Assumptions wallcp89_M_pos.
Print Assumptions wallcp89_pin_64B_le_M.
Print Assumptions wallcp89_mul_pow_distr.
Print Assumptions wallcp89_swap_transport.
Print Assumptions wallcp89_Rq_bounds.
Print Assumptions wallcp89_Rq_semantics.
Print Assumptions wallcp89_Mq_pin.
Print Assumptions wallcp89_lnD_lb_gt_54_13.
Print Assumptions wallcp89_Rq_tail_pos.
