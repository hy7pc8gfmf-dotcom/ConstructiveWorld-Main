(* ====================================================================== *)
(* File        : cwb_rs_balanced_leaf_join0.v                             *)
(* Mission     : the face factorial_join_0_360360 of the donor Rosser     *)
(*               Schoenfeld module (FactorialData.lean line 78, namespace *)
(*               RS12Factorial), cast on the pure constructive surface of *)
(*               the zero-axiom standard.  The donor statement reads: for *)
(*               every natural n below 360360, the floor numerator of the *)
(*               certificate table at n is at least the block lower bound.*)
(*               The donor proof composes the twelve certificate shards   *)
(*               of the period by the join face floorBlock_join in a tree *)
(*               of eleven joins; the cast keeps that structure.  The     *)
(*               twelve shard faces are the public faces of the leaf      *)
(*               cwb_rs_balanced: the three roster shards by name, and    *)
(*               the nine further shards decided there, each by the       *)
(*               soundness bridge over one kernel decision of the checker *)
(*               twin on its 30030-point interval.  This leaf joins them  *)
(*               along the donor tree, and its root is the roster face.   *)
(*               Every statement is the block certificate rsB_blockCert,  *)
(*               the donor statement with its orders and bound in Set.    *)
(* Dependencies: cwb_rs_weighted and cwb_rs_balanced of the same          *)
(*               directory, for the table factorialWeights, the join face *)
(*               floorBlock_join, and the twelve certificate shards       *)
(*               factorial_certificate_00 to factorial_certificate_11.    *)
(*               Stdlib arrives only through those two leaves.            *)
(* References  : RosserSchoenfeld/RS12/FactorialData.lean line 78.        *)
(* Constructivity: no axiom, no classical import, no float; every face is *)
(*               closed at birth by a join over faces already closed.     *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> "" on this file *)
(*               after cwb_rs_weighted.v and cwb_rs_balanced.v.           *)
(* ====================================================================== *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* The join tree of the donor file, in the order of the donor file. *)
Lemma factorial_join_30030_90090 : rsB_blockCert factorialWeights 30030 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_01 factorial_certificate_02). Qed.
Lemma factorial_join_0_90090 : rsB_blockCert factorialWeights 0 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_00 factorial_join_30030_90090). Qed.
Lemma factorial_join_120120_180180 : rsB_blockCert factorialWeights 120120 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_04 factorial_certificate_05). Qed.
Lemma factorial_join_90090_180180 : rsB_blockCert factorialWeights 90090 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_03 factorial_join_120120_180180). Qed.
Lemma factorial_join_0_180180 : rsB_blockCert factorialWeights 0 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_90090 factorial_join_90090_180180). Qed.
Lemma factorial_join_210210_270270 : rsB_blockCert factorialWeights 210210 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_07 factorial_certificate_08). Qed.
Lemma factorial_join_180180_270270 : rsB_blockCert factorialWeights 180180 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_06 factorial_join_210210_270270). Qed.
Lemma factorial_join_300300_360360 : rsB_blockCert factorialWeights 300300 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_10 factorial_certificate_11). Qed.
Lemma factorial_join_270270_360360 : rsB_blockCert factorialWeights 270270 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_09 factorial_join_300300_360360). Qed.
Lemma factorial_join_180180_360360 : rsB_blockCert factorialWeights 180180 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_180180_270270 factorial_join_270270_360360). Qed.

(* The roster face b2-23: the donor join of the two halves of the
   period, in the order of the donor file. *)
Theorem factorial_join_0_360360 : rsB_blockCert factorialWeights 0 360360.
Proof.
  exact (floorBlock_join factorialWeights 0 180180 360360
           factorial_join_0_180180 factorial_join_180180_360360).
Qed.

Print Assumptions factorial_join_0_360360.
