(* File          : cwb_rs_balanced_leaf_data10.v
   Mission       : shard certificate rsB_shard_cert10 of the donor Rosser Schoenfeld
                   module (FactorialData10.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 300300 to 330330.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData10.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data10.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert10 : rsB_blockCert factorialWeights 300300 330330.
Proof. exact (rsB_blockCert_of_checkZ 300300 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert10.
