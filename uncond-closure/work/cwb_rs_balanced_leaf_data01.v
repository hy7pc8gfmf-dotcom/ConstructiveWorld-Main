(* File          : cwb_rs_balanced_leaf_data01.v
   Mission       : shard certificate rsB_shard_cert01 of the donor Rosser Schoenfeld
                   module (FactorialData01.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 30030 to 60060.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData01.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data01.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert01 : rsB_blockCert factorialWeights 30030 60060.
Proof. exact (rsB_blockCert_of_checkZ 30030 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert01.
