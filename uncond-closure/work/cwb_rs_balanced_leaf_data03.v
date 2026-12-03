(* File          : cwb_rs_balanced_leaf_data03.v
   Mission       : shard certificate rsB_shard_cert03 of the donor Rosser Schoenfeld
                   module (FactorialData03.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 90090 to 120120.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData03.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data03.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert03 : rsB_blockCert factorialWeights 90090 120120.
Proof. exact (rsB_blockCert_of_checkZ 90090 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert03.
