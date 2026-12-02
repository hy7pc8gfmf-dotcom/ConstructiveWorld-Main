(* ===================================================================== *)
(* File name: leaf_wall                                               *)
(* Mission: the wall direct segment [1,120]: the lcm fold over 1..m and the *)
(*   pointwise check lcm_upto (4 n) <= 65^n over the whole segment.   *)
(* Statement inventory: Definitions: cp89_data_lcm_upto, cp89_data_wall_scan. Lemmas: *)
(*   the scan truth.                                                  *)
(* Dependencies: stdlib only (NArith, ZArith, QArith, List), leaf modules: *)
(*   leaf_replay                                                      *)
(* Build form: coqc -native-compiler no -q -Q "D:/ComplexAnalysis/attn/r1-cast-20261120/work" "" "D:/ComplexAnalysis/attn/r1-cast-20261120/work/leaf_wall.v" *)
(* ===================================================================== *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_replay.


(* ---------------- block G: wall direct segment [1,120] ---------------- *)
Definition cp89_data_lcm_upto (m : N) : N :=
  fold_left (fun a n => N.lcm a (N.of_nat n)) (seq (1 : nat) (N.to_nat m)) (1 : N).
Definition cp89_data_wall_scan : bool :=
  forallb (fun n => N.leb (cp89_data_lcm_upto (N.mul (4 : N) (N.of_nat n)))
                          (N.pow (65 : N) (N.of_nat n)))
          (seq (1 : nat) (120 : nat)).
Lemma cp89_data_wall_scan_true : cp89_data_wall_scan = true.
Proof. vm_compute. reflexivity. Qed.



Print Assumptions cp89_data_wall_scan_true.

