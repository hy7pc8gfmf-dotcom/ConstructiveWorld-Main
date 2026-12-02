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

(* The last three certificate shards of the period, in donor order. *)
Lemma factorial_certificate_08 : rsB_blockCert factorialWeights 240240 270270.
Proof. exact (rsB_blockCert_of_checkZ 240240 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_09 : rsB_blockCert factorialWeights 270270 300300.
Proof. exact (rsB_blockCert_of_checkZ 270270 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_10 : rsB_blockCert factorialWeights 300300 330330.
Proof. exact (rsB_blockCert_of_checkZ 300300 30030 ltac:(vm_compute; reflexivity)). Qed.

Print Assumptions factorial_certificate_08.
Print Assumptions factorial_certificate_09.
Print Assumptions factorial_certificate_10.
