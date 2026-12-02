(* File          : cwb_rs_balanced_leaf_data05.v
   Mission       : shard certificate rsB_shard_cert05 of the donor Rosser Schoenfeld
                   module (FactorialData05.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 150150 to 180180.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData05.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data05.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert05 : rsB_blockCert factorialWeights 150150 180180.
Proof. exact (rsB_blockCert_of_checkZ 150150 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert05.
