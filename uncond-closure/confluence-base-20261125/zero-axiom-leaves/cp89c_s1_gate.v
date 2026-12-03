(* ===================================================================== *)
(* File name: cp89c_s1_gate.v                                            *)
(* Mission: block gate scaffold for the weight-table leaf group.  Loads  *)
(*   the four leaves directly and Checks the key statement names, so     *)
(*   that the export surface of every leaf resolves; then prints the     *)
(*   assumptions of the four computational lemmas.  Verification         *)
(*   scaffold only: not a production file, not a dependency hub,         *)
(*   consumed by nobody.                                                 *)
(* Statement inventory: no new statements; twelve Check commands and     *)
(*   four Print Assumptions commands.                                    *)
(* Dependencies: cp89c_s1_leaf_table; cp89c_s1_leaf_vsum;                *)
(*   cp89c_s1_leaf_gamma; cp89c_s1_leaf_ratio.                           *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s1_gate.v                                                     *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List.

Require Import cp89c_s1_leaf_table.
Require Import cp89c_s1_leaf_vsum.
Require Import cp89c_s1_leaf_gamma.
Require Import cp89c_s1_leaf_ratio.

(* table leaf *)
Check cp89_R17.
Check cp89_v.
Check cp89_v_window.
Check cp89_v_of_vtab.
Check cp89_v_window_ok.
Check cp89_v_window_ok_true.
(* weight-sum leaf *)
Check cp89_vsum_Z.
Check cp89_vsum_Z_eq.
(* absolute-moment leaf *)
Check cp89_gamma.
Check cp89_gamma_eq.
(* rational-sum leaf *)
Check cp89_vsum_ratio.
Check cp89_v_cond114.

Print Assumptions cp89_v_window_ok_true.
Print Assumptions cp89_vsum_Z_eq.
Print Assumptions cp89_gamma_eq.
Print Assumptions cp89_v_cond114.
