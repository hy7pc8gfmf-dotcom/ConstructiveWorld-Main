(* ===================================================================== *)
(* File name: cp89c_s4_gate.v                                            *)
(* Mission: block gate scaffold for the completeness leaf group.  Loads  *)
(*   the two leaves directly and Checks the key statement names, so      *)
(*   that the export surface resolves; prints the assumptions of the     *)
(*   computational lemma and of the other lemmas; and shows that the     *)
(*   replay of the data leaves walks the scaled list whose count the     *)
(*   facts leaf pins.  Verification scaffold only: not a production      *)
(*   file, not a dependency hub, consumed by nobody.                     *)
(* Statement inventory: no new statements; eighteen Check commands,     *)
(*   one Print command and eleven Print Assumptions commands.            *)
(* Dependencies: leaf_events_e (events_scaled); leaf_replay              *)
(*   (cp89_data_acc_replay_run); cp89c_s4_leaf_sweep;                    *)
(*   cp89c_s4_leaf_facts.                                                *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s4_gate.v                                                     *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List.

Require Import leaf_events_e.
Require Import leaf_replay.
Require Import cp89c_s4_leaf_sweep.
Require Import cp89c_s4_leaf_facts.

(* sweep leaf *)
Check cp89_spf.
Check cp89_pp_event.
Check cp89_pps_of.
Check cp89_expected_pps.
Check cp89_events_qp.
Check cp89_sweep_eq.
(* facts leaf *)
Check cp89_spf_none_step.
Check cp89_spf_none_bound.
Check cp89_spf_total.
Check cp89_zip_spec.
Check cp89_events_eq_map.
Check cp89_events_eq.
Check cp89_scaled_count.
Check cp89_sweep_count.
Check cp89_sweep_count_up.
Check cp89_sweep_count_lo.
(* the replay of the data leaves walks the scaled list *)
Check cp89_data_acc_replay_run.
Print cp89_data_acc_replay_run.
Check events_scaled.

Print Assumptions cp89_sweep_eq.
Print Assumptions cp89_spf_none_step.
Print Assumptions cp89_spf_none_bound.
Print Assumptions cp89_spf_total.
Print Assumptions cp89_zip_spec.
Print Assumptions cp89_events_eq_map.
Print Assumptions cp89_events_eq.
Print Assumptions cp89_scaled_count.
Print Assumptions cp89_sweep_count.
Print Assumptions cp89_sweep_count_up.
Print Assumptions cp89_sweep_count_lo.
