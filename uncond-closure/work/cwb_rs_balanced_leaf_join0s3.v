(* ====================================================================== *)
(* File        : cwb_rs_balanced_leaf_join0s3.v                           *)
(* Mission     : the three certificate shards of the period from 240240   *)
(*               to 330330 that carry the face factorial_join_0_360360    *)
(*               of cwb_rs_balanced_leaf_join0, each cast by the          *)
(*               soundness bridge rsB_blockCert_of_checkZ of              *)
(*               cwb_rs_balanced over one kernel decision of the checker  *)
(*               twin on the whole shard interval of 30030 points; the    *)
(*               decision is exact, over the binary integer parts of the  *)
(*               rational table.  Every statement of this leaf is the     *)
(*               block certificate rsB_blockCert, the donor statement     *)
(*               with its two orders and its rational bound carried by    *)
(*               Set.                                                     *)
(* Dependencies: cwb_rs_weighted and cwb_rs_balanced of the same          *)
(*               directory.  Stdlib arrives only through those leaves.    *)
(* References  : RosserSchoenfeld/RS12/FactorialData08.lean line 2060,    *)
(*               FactorialData09.lean line 2060, FactorialData10.lean     *)
(*               line 2060 (namespace RS12Factorial).                     *)
(* Constructivity: no axiom, no classical import, no float; each face is  *)
(*               closed at birth by a kernel computation.                 *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> "" on this file *)
(*               after cwb_rs_weighted.v and cwb_rs_balanced.v, before    *)
(*               cwb_rs_balanced_leaf_join0.v.                            *)
(* ====================================================================== *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* The last three certificate shards of the period, in donor order. *)
Lemma factorial_certificate_08 : rsB_blockCert factorialWeights 240240 270270.
Proof. exact (rsB_blockCert_of_checkZ 240240 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_09 : rsB_blockCert factorialWeights 270270 300300.
Proof. exact (rsB_blockCert_of_checkZ 270270 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_10 : rsB_blockCert factorialWeights 300300 330330.
Proof. exact (rsB_blockCert_of_checkZ 300300 30030 ltac:(vm_compute; reflexivity)). Qed.

Print Assumptions factorial_certificate_08.
Print Assumptions factorial_certificate_09.
Print Assumptions factorial_certificate_10.
