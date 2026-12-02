(* ===================================================================== *)
(* File name: cp89c_s3_gate.v                                            *)
(* Mission: block gate scaffold for the interval-table leaf group.       *)
(*   Loads the leaf directly, together with the data leaf that holds the *)
(*   two tables, and Checks the key statement names, so that the export  *)
(*   surface resolves; then prints the assumptions of the computational  *)
(*   lemma and of the validity lemmas.  Verification scaffold only: not  *)
(*   a production file, not a dependency hub, consumed by nobody.        *)
(* Statement inventory: no new statements; eleven Check commands and     *)
(*   five Print Assumptions commands.                                    *)
(* Dependencies: leaf_machine (Ipairs, Jpairs, cp89_data_pairs_count);   *)
(*   cp89c_s3_leaf_pairs.                                                *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s3_gate.v                                                     *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List.

Require Import leaf_machine.
Require Import cp89c_s3_leaf_pairs.

(* the two tables and their row count, in the data leaf *)
Check Ipairs.
Check Jpairs.
Check cp89_data_pairs_count.
(* the interval-table leaf *)
Check cp89_I_ok.
Check cp89_J_ok.
Check cp89_pairs_scan_true.
Check cp89_seqN_in_interval.
Check cp89_I_ok_spec.
Check cp89_J_ok_spec.
Check cp89_pairs_upper_valid.
Check cp89_pairs_lower_valid.

Print Assumptions cp89_pairs_scan_true.
Print Assumptions cp89_I_ok_spec.
Print Assumptions cp89_J_ok_spec.
Print Assumptions cp89_pairs_upper_valid.
Print Assumptions cp89_pairs_lower_valid.
