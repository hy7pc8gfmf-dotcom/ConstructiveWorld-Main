(* Mission: Unconditional-consistency closure deliver face (short-name world).
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
Require Export cwb_rs_balanced_leaf_join0.
Require Export cwb_rs_balanced_leaf_cert11.

Check factorial_join_0_360360.
Check factorial_certificate_11.
