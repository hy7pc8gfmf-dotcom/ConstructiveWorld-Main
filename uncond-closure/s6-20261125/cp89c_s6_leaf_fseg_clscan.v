(* ===================================================================== *)
(* File: cp89c_s6_leaf_fseg_clscan.v                                     *)
(* Mission: the per-event grid-to-bracket bridge for the W-41b finite-   *)
(*   segment lower bound: for every pinned event (q, p, cu, cl) below    *)
(*   100000, the floor'd grid value cl is at most 2^40 * logp_lb p,      *)
(*   where logp_lb is the certified per-prime atanh lower bracket of     *)
(*   leaf_pp113. This connects the replay accumulator of leaf_replay     *)
(*   (which certifies Lminus_cert * (next - 1) against the grid sum) to  *)
(*   the psi step-sum of cp89c_s6_leaf_fseg_lower (whose step weight is  *)
(*   logp_lb of the new part). Data face only, discharged by vm_compute. *)
(* Statements: Definitions: cl_check, cl_scan. Lemmas: cl_scan_true      *)
(*   (the scan truth).                                                   *)
(* Dependencies: stdlib (NArith, ZArith, QArith, List); leaf_replay      *)
(*   (which exports the pinned event data chain down to leaf_pp113,      *)
(*   leaf_lnkit, leaf_constants, leaf_machine, leaf_fscan). No           *)
(*   Reals-class import anywhere on this dependency closure.             *)
(* Build form: coqc -native-compiler no -q -Q <s6dir> ""                *)
(*   -Q <zero-axiom-leaves> "" cp89c_s6_leaf_fseg_clscan.v               *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List.
Require Import leaf_replay.

Local Open Scope N_scope.
Local Open Scope Q_scope.

Definition cl_check (e : N * N * N * N) : bool :=
  match e with
  | (q, p, cu, cl) =>
      Qle_bool (cp89_data_qN cl)
               (Qmult (cp89_data_qN cp89_data_two40) (cp89_data_logp_lb p))
  end.

Definition cl_scan : bool := forallb cl_check events_scaled.

Lemma cl_scan_true : cl_scan = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions cl_scan_true.
