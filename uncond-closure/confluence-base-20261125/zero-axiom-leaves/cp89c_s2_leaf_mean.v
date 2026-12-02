(* ===================================================================== *)
(* File name: cp89c_s2_leaf_mean.v                                       *)
(* Mission: the mean value of the periodic machine over one period: the  *)
(*   sum of F over the points of the period, and one computational       *)
(*   lemma pinning twice the sum to three times the period.              *)
(* Statement inventory: cp89_F_sum_tau (Definition); cp89_F_mean (Lemma,  *)
(*   closed by vm_compute).                                              *)
(* Dependencies: stdlib (NArith, ZArith, List); cp89c_s2_leaf_period      *)
(*   (cp89_F, cp89_F_tau_window).                                        *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s2_leaf_mean.v                                                *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List.

Require Import cp89c_s2_leaf_period.

Definition cp89_F_sum_tau : Z :=
  fold_right (fun x acc => Z.add (cp89_F x) acc) (0 : Z) cp89_F_tau_window.

Lemma cp89_F_mean : (2 * cp89_F_sum_tau = 3 * 30030)%Z.
Proof. vm_compute. reflexivity. Qed.
