(* ===================================================================== *)
(* File name: leaf_fscan                                              *)
(* Mission: the three period-scale F scans: the pointwise bounds -1 <= F <= *)
(*   4, the mean identity 2 * sum = 3 * 30030, and the shift          *)
(*   periodicity F(x + 30030) = F(x) over one full period. The scan   *)
(*   counts are carried as N.to_nat of N literals so no numeral lands *)
(*   in unary nat.                                                    *)
(* Statement inventory: Definitions: cp89_data_F_bounds, cp89_data_F_mean, *)
(*   cp89_data_F_period. Lemmas: their boolean re-checks.             *)
(* Dependencies: stdlib only (NArith, ZArith, QArith, List), leaf modules: *)
(*   leaf_machine                                                     *)
(* Build form: coqc -native-compiler no -q -Q "D:/ComplexAnalysis/attn/r1-cast-20261120/work" "" "D:/ComplexAnalysis/attn/r1-cast-20261120/work/leaf_fscan.v" *)
(* ===================================================================== *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_machine.


Definition cp89_data_F_bounds : bool :=
  forallb (fun n => andb (Z.leb (Z.opp (1 : Z)) (cp89_data_F (N.of_nat n)))
                         (Z.leb (cp89_data_F (N.of_nat n)) (4 : Z)))
          (seq (0 : nat) (N.to_nat cp89_data_tau)).
Lemma cp89_data_F_bounds_true : cp89_data_F_bounds = true.
Proof. vm_compute. reflexivity. Qed.

Definition cp89_data_F_mean : bool :=
  Z.eqb (Z.mul (2 : Z)
            (fold_right (fun n acc => Z.add (cp89_data_F (N.of_nat n)) acc) Z0
                        (seq (0 : nat) (N.to_nat cp89_data_tau))))
        (Z.mul (3 : Z) (30030 : Z)).
Lemma cp89_data_F_mean_true : cp89_data_F_mean = true.
Proof. vm_compute. reflexivity. Qed.

Definition cp89_data_F_period : bool :=
  forallb (fun n => Z.eqb (cp89_data_F (N.add (N.of_nat n) cp89_data_tau))
                          (cp89_data_F (N.of_nat n)))
          (seq (0 : nat) (N.to_nat cp89_data_tau)).
Lemma cp89_data_F_period_true : cp89_data_F_period = true.
Proof. vm_compute. reflexivity. Qed.



Print Assumptions cp89_data_F_bounds_true.

