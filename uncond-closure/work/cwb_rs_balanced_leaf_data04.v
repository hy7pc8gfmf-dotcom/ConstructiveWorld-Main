(* File          : cwb_rs_balanced_leaf_data04.v
   Mission       : shard certificate rsB_shard_cert04 of the donor Rosser Schoenfeld
                   module (FactorialData04.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 120120 to 150150.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData04.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data04.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert04 : rsB_blockCert factorialWeights 120120 150150.
Proof. exact (rsB_blockCert_of_checkZ 120120 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert04.
