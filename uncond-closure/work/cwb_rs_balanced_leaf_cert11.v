(* ====================================================================== *)
(* File        : cwb_rs_balanced_leaf_cert11.v                            *)
(* Mission     : face factorial_certificate_11 of the donor Rosser        *)
(*               Schoenfeld module (FactorialData11.lean line 2060,       *)
(*               namespace RS12Factorial): the certificate table          *)
(*               factorialWeights carries the block certificate on the    *)
(*               interval from 330330 to 360360; at every point of that   *)
(*               interval the floor numerator of the table is at least    *)
(*               the block lower bound; the statement is the Set-carried  *)
(*               block certificate rsB_blockCert.                         *)
(* Dependencies: cwb_rs_weighted (factorialWeights, floorNumerator);      *)
(*               cwb_rs_balanced (rsB_blockCert, the two shard halves     *)
(*               factorial_join_330330_345330 and                         *)
(*               factorial_join_345330_360360, and the donor face         *)
(*               factorial_certificate_11 composed from them).            *)
(* References  : RosserSchoenfeld/RS12/FactorialData11.lean lines 13 to   *)
(*               2062, namespace RS12Factorial: the interval from 330330  *)
(*               to 360360 is tiled by 121 donor blocks, 120 of 250       *)
(*               points and one of 30 points, composed by joins; the      *)
(*               last join is the donor face at line 2060, and this leaf  *)
(*               carries that face under its own name.                    *)
(* Constructivity: the face is the donor join chain over the two shard    *)
(*               halves, carried by cwb_rs_balanced; the leaf adds no     *)
(*               computation of its own and no axiom; carriers are nat    *)
(*               and Q only.                                              *)
(* Build       : coqc -native-compiler no -q -Q . ""                      *)
(*               cwb_rs_balanced_leaf_cert11.v                            *)
(* ====================================================================== *)

Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Theorem factorial_certificate_11 : rsB_blockCert factorialWeights 330330 360360.
Proof. exact cwb_rs_balanced.factorial_certificate_11. Qed.

Print Assumptions factorial_certificate_11.
