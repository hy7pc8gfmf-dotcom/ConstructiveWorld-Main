(* ===================================================================== *)
(* File: cp89c_s6_leaf_fseg_wfe.v                                    *)
(* Mission: the per-event form of the W-41b finite-segment kit face over *)
(*   the E pinned stock chunk. The stock chunk truth                *)
(*   cp89_data_events_wf_e_true certifies, through the forallb scan      *)
(*   over the chunk, that every event (q, p, cu, cl) of the chunk passes *)
(*   the primality walk on p, stays below Nbig, and is a genuine prime   *)
(*   power of p with exponent at most 20. This leaf turns the chunk fact *)
(*   into the per-event form fseg_wf_true_e consumed by                   *)
(*   cp89c_s6_leaf_fseg_lower.                                           *)
(* Statements: Lemmas: fseg_wf_true_e.                                    *)
(* Dependencies: stdlib (NArith, ZArith, QArith, List); leaf_replay      *)
(*   (which exports the pinned event chain); cp89c_s6_leaf_fseg_scans    *)
(*   (the fseg_wfchk face and the scan truths). No Reals-class import    *)
(*   anywhere on this dependency closure.                                *)
(* Build form: coqc -native-compiler no -q -Q <s6dir> ""                *)
(*   -Q <zero-axiom-leaves> "" cp89c_s6_leaf_fseg_wfe.v              *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List.

Require Import leaf_replay.
Require Import cp89c_s6_leaf_fseg_scans.

Local Open Scope N_scope.

Lemma fseg_wf_true_e : forall e, In e cp89_data_events_scaled_e -> fseg_wfchk e = true.
Proof.
  intros e He.
  pose proof (proj1 (andb_true_iff _ _) cp89_data_events_wf_e_true) as [_ Hf].
  exact (proj1 (forallb_forall
           (fun ev => match ev with
                      | (q, p, cu, cl) =>
                          andb (cp89_data_primeb p)
                               (andb (N.leb q cp89_data_Nbig)
                                     (cp89_data_powcheck 20 q p))
                      end) cp89_data_events_scaled_e) Hf e He).
Qed.

Print Assumptions fseg_wf_true_e.
