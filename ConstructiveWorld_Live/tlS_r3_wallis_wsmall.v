(* Mission: R3 Wallis-product tailchain face.
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.

Open Scope Q_scope.

Lemma tlR_wclose_small : QltT (tlR_wclose 40 - 1) (1 / 80).
Proof. vm_compute. apply id_refl. Qed.
