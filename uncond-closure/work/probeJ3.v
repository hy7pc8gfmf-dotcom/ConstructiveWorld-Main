(* minimal probe: kitorder pair evaluation for one large prime *)
From Stdlib Require Import QArith ZArith Arith.
Require Export leaf_pp113.

Definition pn : N := Z.to_N (Z.of_nat (99991%nat)).

Lemma one_item : Qle_bool (cp89_data_logp_lb pn)
                          (cp89_data_logp_ub pn) = true.
Proof. vm_compute. reflexivity. Qed.
