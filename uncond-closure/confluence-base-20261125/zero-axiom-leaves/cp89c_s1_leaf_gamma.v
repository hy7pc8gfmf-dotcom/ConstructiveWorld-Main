(* ===================================================================== *)
(* File name: cp89c_s1_leaf_gamma.v                                      *)
(* Mission: the absolute moment of the m = 17 table.  cp89_gamma adds    *)
(*   |v(k)| * k over the support, and one computational lemma pins the   *)
(*   value 451.                                                          *)
(* Statement inventory: cp89_gamma (Definition);                         *)
(*   cp89_gamma_eq (Lemma, closed by vm_compute).                        *)
(* Dependencies: stdlib (NArith, ZArith, List); cp89c_s1_leaf_table      *)
(*   (cp89_R17, cp89_v).                                                 *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s1_leaf_gamma.v                                               *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List.

Require Import cp89c_s1_leaf_table.

Definition cp89_gamma : N :=
  fold_right (fun k acc => N.add (N.mul (Z.to_N (Z.abs (cp89_v k))) k) acc)
             (0 : N) cp89_R17.

Lemma cp89_gamma_eq : N.eqb cp89_gamma (451 : N) = true.
Proof. vm_compute. reflexivity. Qed.
