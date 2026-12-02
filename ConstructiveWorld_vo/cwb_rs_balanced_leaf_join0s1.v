(* Mission: Join aggregation leaf for the balance certificate chain.
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* The first three certificate shards of the period, in donor order. *)
Lemma factorial_certificate_01 : rsB_blockCert factorialWeights 30030 60060.
Proof. exact (rsB_blockCert_of_checkZ 30030 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_02 : rsB_blockCert factorialWeights 60060 90090.
Proof. exact (rsB_blockCert_of_checkZ 60060 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_03 : rsB_blockCert factorialWeights 90090 120120.
Proof. exact (rsB_blockCert_of_checkZ 90090 30030 ltac:(vm_compute; reflexivity)). Qed.

Print Assumptions factorial_certificate_01.
Print Assumptions factorial_certificate_02.
Print Assumptions factorial_certificate_03.
