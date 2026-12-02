(* File          : cwb_rs_balanced_leaf_data09.v
   Mission       : shard certificate rsB_shard_cert09 of the donor Rosser Schoenfeld
                   module (FactorialData09.lean, namespace RS12Factorial): the table
                   factorialWeights carries the block certificate on the interval
                   from 270270 to 300300.
   Dependencies  : cwb_rs_weighted, cwb_rs_balanced.
   References    : RosserSchoenfeld/RS12/FactorialData09.lean.
   Constructivity: one kernel decision of the binary block checker; no axiom.
   Build         : coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data09.v *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert09 : rsB_blockCert factorialWeights 270270 300300.
Proof. exact (rsB_blockCert_of_checkZ 270270 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert09.
