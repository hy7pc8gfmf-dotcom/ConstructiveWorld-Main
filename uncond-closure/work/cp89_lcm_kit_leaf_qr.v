(* cp89_lcm_kit_leaf_qr.v
   file: work_qcast_20261123/cp89_lcm_kit_leaf_qr.v
   mission: leaf 3 of the lcm-kit cast, the conversion leaf in the
   zero-axiom Q-enclosure form: the certified ln 2 bracket literals
   ln2_S40, ln2_hi and ln2_lo with their pin and width faces, the
   N-level split sieve data cp89_split and logp_ub_data.  The earlier
   Reals-based leaf carried the N-carried Chebyshev wrappers psiN,
   thetaN and pdiffN over the Stdlib Reals ln; those wrappers are
   retired with the Reals header - their consumers (the psi-bound wall
   faces) restate over the Q-enclosure brackets supplied by this kit
   (per-prime bracket pairs logp_lb/logp_ub of leaf_lower combined by
   the leaf-1 factorization structures), and the real-layer readings
   of the bracket faces are annotations per the piu_zz_nail_mu
   convention.  Every face here is closed at birth.
   statement inventory: ln2_S40, ln2_hi, ln2_lo, ln2_pin_40, ln2_width,
   cp89_split, logp_ub_data, logp_ub_data_eq of the conversion export
   surface, plus the supporting vm-computed pins.
   dependencies: Stdlib QArith Qabs ZArith Lia Lqa; cp89_lcm_kit_leaf_lcm,
   cp89_lcm_kit_leaf_ln.
   build: coqc -native-compiler no -q -Q <workdir> "" cp89_lcm_kit_leaf_qr.v
*)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.
From Stdlib Require Import List.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import cp89_lcm_kit_leaf_ln.

Open Scope Q_scope.

(* ==================== the certified ln 2 bracket literals ==================== *)

Definition ln2_S40 : Q := (1017993251683865178040715701 # 1468653815862788621126860800)%Q.

Definition ln2_hi : Q := ln2_S40 + (1 # (41 * 2 ^ 40))%Q.

Definition ln2_lo : Q := ln2_S40.

(* the pin: the 40th partial sum of sum 1/(k 2^k) equals the literal *)
Lemma ln2_pin_40 : ln2_pos_partial 40 == ln2_S40.
Proof. vm_compute. reflexivity. Qed.

(* the width face: the bracket is nondegenerate *)
Lemma ln2_width : QltT ln2_lo ln2_hi.
Proof.
  unfold ln2_hi, ln2_lo, QltT. cbv.
  apply id_refl.
Qed.

(* ==================== N-level split sieve data ==================== *)

Lemma cp89_split : forall p : N, N * N * N.
Proof.
  intro p. exact (p, N.log2 p, (p - 2 ^ N.log2 p)%N).
Defined.

Definition logp_ub_data : list (N * N * N) :=
  map cp89_split (primes_upto (100000)%N).

Lemma logp_ub_data_eq : logp_ub_data = map cp89_split (primes_upto (100000)%N).
Proof. reflexivity. Qed.
