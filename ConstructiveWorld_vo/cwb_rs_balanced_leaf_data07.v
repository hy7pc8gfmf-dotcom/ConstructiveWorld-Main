(* Mission: Balance-certificate data table: the literal rational certificate block.
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert07 : rsB_blockCert factorialWeights 210210 240240.
Proof. exact (rsB_blockCert_of_checkZ 210210 30030 ltac:(vm_compute; reflexivity)). Qed.
Print Assumptions rsB_shard_cert07.
