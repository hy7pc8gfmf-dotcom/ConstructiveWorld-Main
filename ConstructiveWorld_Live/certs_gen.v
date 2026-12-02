(* Mission: Certificate leaf of the balanced RS closure.
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_machine.
Require Export leaf_fscan.
Require Export leaf_constants.
Require Export leaf_lnkit.
Require Export leaf_pp113.
Require Export leaf_splits_a.
Require Export leaf_splits_b.
Require Export leaf_splits_c.
Require Export leaf_splits_d.
Require Export leaf_events_a.
Require Export leaf_events_b.
Require Export leaf_events_c.
Require Export leaf_events_d.
Require Export leaf_events_e.
Require Export leaf_replay.
Require Export leaf_wall.
Require Export leaf_wb_a.
Require Export leaf_wb_b.

