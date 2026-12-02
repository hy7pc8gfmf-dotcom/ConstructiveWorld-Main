(* ===================================================================== *)
(* File name: cp89c_s1_leaf_vsum.v                                       *)
(* Mission: the weight sum of the m = 17 table.  cp89_vsum_Z adds cp89_v *)
(*   over the support, and one computational lemma pins the value -3.    *)
(* Statement inventory: cp89_vsum_Z (Definition);                        *)
(*   cp89_vsum_Z_eq (Lemma, closed by vm_compute).                       *)
(* Dependencies: stdlib (NArith, ZArith, List); cp89c_s1_leaf_table      *)
(*   (cp89_R17, cp89_v).                                                 *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s1_leaf_vsum.v                                                *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List.

Require Import cp89c_s1_leaf_table.

Definition cp89_vsum_Z : Z :=
  fold_right (fun k acc => Z.add (cp89_v k) acc) (0 : Z) cp89_R17.

Lemma cp89_vsum_Z_eq : Z.eqb cp89_vsum_Z (Z.opp (3 : Z)) = true.
Proof. vm_compute. reflexivity. Qed.
