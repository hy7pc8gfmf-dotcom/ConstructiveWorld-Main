(* ===================================================================== *)
(* File name: certs_gen.v                                                *)
(* Mission: thin aggregate of the certificate leaf modules for the       *)
(*   Chebyshev wall and prime window casting (source paper: Costa        *)
(*   Pereira, Acta Arithmetica 52). This file carries no definitions or  *)
(*   proofs of its own; it re-exports every leaf so downstream modules   *)
(*   that Require Import certs_gen see exactly the same name surface     *)
(*   as the earlier single-file form.                                    *)
(* Statement inventory: the union of the leaf export surfaces: the       *)
(*   m=17 machine data and scans, the certified rational constants, the  *)
(*   ln-kit literals and bridges, the small segment up to 113, the four  *)
(*   splits chunks with the pinned splits face, the two event chunks     *)
(*   with the pinned events and events_scaled faces and the grid kit     *)
(*   checks, the two-sided grid replay, the wall direct segment, and the *)
(*   two window-bridge halves with the wb grid, the product literals and *)
(*   the combined checks.                                                *)
(* Dependencies: stdlib only; the fifteen leaf modules of this sandbox.   *)
(* Build form: coqc -native-compiler no -q -Q "D:/ComplexAnalysis/attn/r1-cast-20261120/work" "" "D:/ComplexAnalysis/attn/r1-cast-20261120/work/certs_gen.v" *)
(* ===================================================================== *)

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

