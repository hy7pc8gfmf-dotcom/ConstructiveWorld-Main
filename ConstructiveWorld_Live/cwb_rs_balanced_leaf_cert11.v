(* Mission: Certificate leaf of the balanced RS closure.
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Theorem factorial_certificate_11 : rsB_blockCert factorialWeights 330330 360360.
Proof. exact cwb_rs_balanced.factorial_certificate_11. Qed.

Print Assumptions factorial_certificate_11.
