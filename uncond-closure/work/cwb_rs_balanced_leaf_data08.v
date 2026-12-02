(* File          : cwb_rs_balanced_leaf_data08.v
   Mission       : shard certificate rsB_shard_cert08 of the donor Rosser Schoenfeld
                   module (FactorialData08.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 240240 to 270270.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData08.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data08.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert08 : rsB_blockCert factorialWeights 240240 270270.
Proof. exact (rsB_blockCert_of_checkZ 240240 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert08.
