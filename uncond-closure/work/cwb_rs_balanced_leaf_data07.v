(* File          : cwb_rs_balanced_leaf_data07.v
   Mission       : shard certificate rsB_shard_cert07 of the donor Rosser Schoenfeld
                   module (FactorialData07.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 210210 to 240240.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData07.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data07.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert07 : rsB_blockCert factorialWeights 210210 240240.
Proof. exact (rsB_blockCert_of_checkZ 210210 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert07.
