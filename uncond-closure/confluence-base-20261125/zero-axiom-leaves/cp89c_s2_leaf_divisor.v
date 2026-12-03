(* ===================================================================== *)
(* File name: cp89c_s2_leaf_divisor.v                                    *)
(* Mission: the divisor identity of the periodic machine: F(x) - F(x-1)  *)
(*   equals the sum of v(k) over the entries k of the support that       *)
(*   divide x.  The divisor sum is defined here, and one computational   *)
(*   lemma checks the identity at the points 1 <= x <= 30030.            *)
(* Statement inventory: cp89_divisor_vsum, cp89_F_divisor_ok             *)
(*   (Definitions); cp89_F_divisor_ok_true (Lemma, closed by vm_compute). *)
(* Dependencies: stdlib (NArith, ZArith, List); cp89c_s1_leaf_table       *)
(*   (cp89_R17, cp89_v); cp89c_s2_leaf_period (cp89_F, cp89_seqN).        *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s2_leaf_divisor.v                                             *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List.

Require Import cp89c_s1_leaf_table.
Require Import cp89c_s2_leaf_period.

Definition cp89_divisor_vsum (x : N) : Z :=
  fold_right (fun k acc => if N.eqb (N.modulo x k) (0 : N) then Z.add (cp89_v k) acc else acc)
             (0 : Z) cp89_R17.

(* The points 1 <= x <= 30030 cover every nonzero residue class modulo    *)
(* the period.  The point x = 0 is left out: there every entry divides,   *)
(* while F(0) - F(0) vanishes.                                           *)
Definition cp89_F_divisor_ok : bool :=
  forallb (fun x => Z.eqb (Z.sub (cp89_F x) (cp89_F (N.pred x))) (cp89_divisor_vsum x))
          (cp89_seqN (N.to_nat (30030 : N)) (1 : N)).

Lemma cp89_F_divisor_ok_true : cp89_F_divisor_ok = true.
Proof. vm_compute. reflexivity. Qed.
