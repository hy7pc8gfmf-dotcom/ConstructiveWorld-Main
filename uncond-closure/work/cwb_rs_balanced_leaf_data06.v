(* File          : cwb_rs_balanced_leaf_data06.v
   Mission       : shard certificate rsB_shard_cert06 of the donor Rosser Schoenfeld
                   module (FactorialData06.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 180180 to 210210.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData06.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data06.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert06 : rsB_blockCert factorialWeights 180180 210210.
Proof. exact (rsB_blockCert_of_checkZ 180180 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert06.
