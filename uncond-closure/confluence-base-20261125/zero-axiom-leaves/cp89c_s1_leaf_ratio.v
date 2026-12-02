(* ===================================================================== *)
(* File name: cp89c_s1_leaf_ratio.v                                      *)
(* Mission: the exact rational sum of v(k)/k over the support of the     *)
(*   m = 17 table.  cp89_vsum_ratio adds the fractions with denominator  *)
(*   k, and one computational lemma pins the reduced sum to 0, which is  *)
(*   condition (1.14) of the paper.                                      *)
(* Statement inventory: cp89_vsum_ratio (Definition);                    *)
(*   cp89_v_cond114 (Lemma, closed by vm_compute).                       *)
(* Dependencies: stdlib (NArith, ZArith, QArith, List, Qreduction);      *)
(*   leaf_machine (cp89_data_Npos); cp89c_s1_leaf_table (cp89_R17,       *)
(*   cp89_v).                                                            *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s1_leaf_ratio.v                                               *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List Qreduction.

Require Import leaf_machine.
Require Import cp89c_s1_leaf_table.

Definition cp89_vsum_ratio : Q :=
  fold_right (fun k acc => Qplus (Qmake (cp89_v k) (cp89_data_Npos k)) acc)
             (Qmake (0 : Z) xH) cp89_R17.

Lemma cp89_v_cond114 : Qeq_bool (Qred cp89_vsum_ratio) (Qmake (0 : Z) xH) = true.
Proof. vm_compute. reflexivity. Qed.
