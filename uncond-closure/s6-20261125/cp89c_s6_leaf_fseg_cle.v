(* ===================================================================== *)
(* File: cp89c_s6_leaf_fseg_cle.v                                        *)
(* Mission: the chunk cl face of the W-41b finite-segment lower bound    *)
(*   over the E pinned stock chunk. The scan cl_check of                 *)
(*   cp89c_s6_leaf_fseg_clscan compares, per pinned event (q, p, cu, cl), *)
(*   the floor'd grid value cl against 2^40 times the certified atanh    *)
(*   lower bracket logp_lb p. The chunk scan is discharged over the E    *)
(*   chunk alone and turned into the per-event form, so that no proof     *)
(*   downstream ever converts a run constant against its defining scan.   *)
(*   The chunk carries the largest primes of the pinned list, so its vm  *)
(*   discharge is the most expensive of the five chunk cl faces; the     *)
(*   chunks a to d are discharged inside cp89c_s6_leaf_fseg_wfa to       *)
(*   cp89c_s6_leaf_fseg_wfd.                                            *)
(* Statements: Lemmas: fseg_cl_true_e, fseg_cl_of_e.                      *)
(* Dependencies: stdlib (NArith, ZArith, QArith, List); leaf_replay      *)
(*   (which exports the pinned event chain); cp89c_s6_leaf_fseg_clscan   *)
(*   (the cl_check face). No Reals-class import anywhere on this         *)
(*   dependency closure.                                                 *)
(* Build form: coqc -native-compiler no -q -Q <s6dir> ""                *)
(*   -Q <zero-axiom-leaves> "" cp89c_s6_leaf_fseg_cle.v                 *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List.

Require Import leaf_replay.
Require Import cp89c_s6_leaf_fseg_clscan.

Local Open Scope N_scope.

(* the chunk cl face: every pinned cl of the stock chunk is at most 2^40
   times the certified atanh lower bracket of its base prime *)
Lemma fseg_cl_true_e : forallb cl_check cp89_data_events_scaled_e = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fseg_cl_of_e : forall e, In e cp89_data_events_scaled_e -> cl_check e = true.
Proof.
  intros e He.
  exact (proj1 (forallb_forall cl_check cp89_data_events_scaled_e)
           fseg_cl_true_e e He).
Qed.

Print Assumptions fseg_cl_true_e.
Print Assumptions fseg_cl_of_e.
