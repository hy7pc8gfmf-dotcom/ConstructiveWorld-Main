(* File          : cwb_rs_balanced_leaf_data11.v
   Mission       : shard certificate rsB_shard_cert11 of the donor Rosser Schoenfeld
                   module (FactorialData11.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 330330 to 360360.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData11.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data11.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert11 : rsB_blockCert factorialWeights 330330 360360.
Proof. exact (rsB_blockCert_of_checkZ 330330 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert11.
