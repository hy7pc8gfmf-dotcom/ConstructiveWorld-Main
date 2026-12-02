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

(* The middle three certificate shards of the period, in donor order. *)
Lemma factorial_certificate_04 : rsB_blockCert factorialWeights 120120 150150.
Proof. exact (rsB_blockCert_of_checkZ 120120 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_06 : rsB_blockCert factorialWeights 180180 210210.
Proof. exact (rsB_blockCert_of_checkZ 180180 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_07 : rsB_blockCert factorialWeights 210210 240240.
Proof. exact (rsB_blockCert_of_checkZ 210210 30030 ltac:(vm_compute; reflexivity)). Qed.

Print Assumptions factorial_certificate_04.
Print Assumptions factorial_certificate_06.
Print Assumptions factorial_certificate_07.
