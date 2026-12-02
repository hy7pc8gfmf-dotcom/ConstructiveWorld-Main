(* Leaf-split proof face of the W bracket (20261126): independent vm_compute
   certificate, retryable per face against gate sweeps and box pressure. *)

(* File        : tlS_r3_wallis_wsmall.v *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Psatz Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.

Open Scope Q_scope.

Lemma tlR_wclose_small : QltT (tlR_wclose 40 - 1) (1 / 80).
Proof. vm_compute. apply id_refl. Qed.
