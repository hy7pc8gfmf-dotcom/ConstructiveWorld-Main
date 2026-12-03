(* File          : cwb_rs_balanced_leaf_data02.v
   Mission       : shard certificate rsB_shard_cert02 of the donor Rosser Schoenfeld
                   module (FactorialData02.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 60060 to 90090.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData02.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data02.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert02 : rsB_blockCert factorialWeights 60060 90090.
Proof. exact (rsB_blockCert_of_checkZ 60060 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert02.
