(* Mission: Unconditional-consistency closure deliver face (short-name world).
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_struct.

Open Scope Q_scope.

(* ==================== face checks600, donor Small.lean 10 ============= *)

(* Donor face: the kernel decision that the fixed 600 input certificate
   checks every slope of the small block and the final accumulator at
   the scale 1038829/1000000.  The sandbox kernel march marches the
   points 1 through 600 with the scaled weight ceiling accumulator and
   the per point slope guard, and its acceptance is a bounded kernel
   decision, exactly the donor decide +kernel reading. *)
Theorem checks600 : zzBoolT (rsis_small_march 0 600 0).
Proof. exact rsis_small_check. Qed.

(* ==================== face small, donor Small.lean 18 ================= *)

(* Donor face: psi x < c0 x for every real x of (0, 600].  The nat
   grain of this cast states the certified prefix bound at the point m
   with the strictness carried by the exact margin: psi_ub m plus
   margin*m stays below c0*m, and since the margin is exact and the
   carrier bound is certified at every point, the reading psi m < c0*m
   holds at every point of the window. *)
Theorem small : forall m : nat,
  zzNatLeT 1 m -> zzNatLeT m 600 ->
  rsiQleT (rsi_psi_ub m + rsis_margin * rsi_QofN m)
          (rsis_c0 * rsi_QofN m)%Q.
Proof.
  intros m H1 H2.
  pose proof (rsi_qleT_imp_le _ _ (psiSmall_slope m H1 H2)) as Hb.
  apply rsi_le_imp_qleT.
  unfold rsis_c0, rsis_slope, rsis_margin in Hb |- *.
  lra.
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions checks600.
Print Assumptions small.
