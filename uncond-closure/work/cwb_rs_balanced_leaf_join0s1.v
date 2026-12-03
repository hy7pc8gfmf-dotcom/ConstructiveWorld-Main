(* ====================================================================== *)
(* File        : cwb_rs_balanced_leaf_join0s1.v                           *)
(* Mission     : the three certificate shards of the period from 30030 to *)
(*               120120 that carry the face factorial_join_0_360360 of    *)
(*               cwb_rs_balanced_leaf_join0, each cast by the soundness   *)
(*               bridge rsB_blockCert_of_checkZ of cwb_rs_balanced over   *)
(*               one kernel decision of the checker twin on the whole     *)
(*               shard interval of 30030 points; the decision is exact,   *)
(*               over the binary integer parts of the rational table.     *)
(*               Every statement of this leaf is the block certificate    *)
(*               rsB_blockCert, the donor statement with its two orders   *)
(*               and its rational bound carried by Set.                   *)
(* Dependencies: cwb_rs_weighted and cwb_rs_balanced of the same          *)
(*               directory.  Stdlib arrives only through those leaves.    *)
(* References  : RosserSchoenfeld/RS12/FactorialData01.lean line 2060,    *)
(*               FactorialData02.lean line 2060, FactorialData03.lean     *)
(*               line 2060 (namespace RS12Factorial).                     *)
(* Constructivity: no axiom, no classical import, no float; each face is  *)
(*               closed at birth by a kernel computation.                 *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> "" on this file *)
(*               after cwb_rs_weighted.v and cwb_rs_balanced.v, before    *)
(*               cwb_rs_balanced_leaf_join0.v.                            *)
(* ====================================================================== *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* The first three certificate shards of the period, in donor order. *)
Lemma factorial_certificate_01 : rsB_blockCert factorialWeights 30030 60060.
Proof. exact (rsB_blockCert_of_checkZ 30030 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_02 : rsB_blockCert factorialWeights 60060 90090.
Proof. exact (rsB_blockCert_of_checkZ 60060 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_03 : rsB_blockCert factorialWeights 90090 120120.
Proof. exact (rsB_blockCert_of_checkZ 90090 30030 ltac:(vm_compute; reflexivity)). Qed.

Print Assumptions factorial_certificate_01.
Print Assumptions factorial_certificate_02.
Print Assumptions factorial_certificate_03.
