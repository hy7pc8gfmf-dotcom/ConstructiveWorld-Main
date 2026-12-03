(* ===================================================================== *)
(* File: cp89c_s6_leaf_fseg_wfa.v                                    *)
(* Mission: the per-event form of the W-41b finite-segment kit face over *)
(*   the A pinned stock chunk. The stock chunk truth                *)
(*   cp89_data_events_wf_a_true certifies, through the forallb scan      *)
(*   over the chunk, that every event (q, p, cu, cl) of the chunk passes *)
(*   the primality walk on p, stays below Nbig, and is a genuine prime   *)
(*   power of p with exponent at most 20. This leaf turns the chunk fact *)
(*   into the per-event form fseg_wf_true_a consumed by                   *)
(*   cp89c_s6_leaf_fseg_lower.                                           *)
(* Statements: Lemmas: fseg_wf_true_a, fseg_cl_true_a,                  *)
(*   fseg_cl_of_a.                                                    *)
(* Dependencies: stdlib (NArith, ZArith, QArith, List); leaf_replay      *)
(*   (which exports the pinned event chain); cp89c_s6_leaf_fseg_scans    *)
(*   (the fseg_wfchk face and the scan truths);                          *)
(*   cp89c_s6_leaf_fseg_clscan (the cl_check face). No Reals-class       *)
(*   anywhere on this dependency closure.                                *)
(* Build form: coqc -native-compiler no -q -Q <s6dir> ""                *)
(*   -Q <zero-axiom-leaves> "" cp89c_s6_leaf_fseg_wfa.v              *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List.

Require Import leaf_replay.
Require Import cp89c_s6_leaf_fseg_clscan.
Require Import cp89c_s6_leaf_fseg_scans.

Local Open Scope N_scope.

Lemma fseg_wf_true_a : forall e, In e cp89_data_events_scaled_a -> fseg_wfchk e = true.
Proof.
  intros e He.
  pose proof (proj1 (andb_true_iff _ _) cp89_data_events_wf_a_true) as [_ Hf].
  exact (proj1 (forallb_forall
           (fun ev => match ev with
                      | (q, p, cu, cl) =>
                          andb (cp89_data_primeb p)
                               (andb (N.leb q cp89_data_Nbig)
                                     (cp89_data_powcheck 20 q p))
                      end) cp89_data_events_scaled_a) Hf e He).
Qed.

(* the chunk cl face: every pinned cl of the stock chunk is at most 2^40
   times the certified atanh lower bracket of its base prime. The scan is
   discharged over the chunk alone, and the per-event form never converts
   a run constant against its defining scan. *)
Lemma fseg_cl_true_a : forallb cl_check cp89_data_events_scaled_a = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fseg_cl_of_a : forall e, In e cp89_data_events_scaled_a -> cl_check e = true.
Proof.
  intros e He.
  exact (proj1 (forallb_forall cl_check cp89_data_events_scaled_a)
           fseg_cl_true_a e He).
Qed.

Print Assumptions fseg_wf_true_a.
Print Assumptions fseg_cl_true_a.
Print Assumptions fseg_cl_of_a.
