(* ===================================================================== *)
(* File name: cp89w_wbq2.v                                                  *)
(* Mission: quarter 2 of the certified bridge segment re-check for D2:  *)
(*   a vm_compute kernel re-run of cp89w_wbchk over the 2th 272-entry   *)
(*   slice of the certs_gen emitted window products, cached in this      *)
(*   module's .vo. Split from the leaf module so each heavy re-check is  *)
(*   one small-peak compile process.                                     *)
(* Statement inventory: Lemma cp89w_wbchk_e2.                           *)
(* Dependencies: stdlib (Arith Bool List); cp89w_wbq0 (the re-checker    *)
(*   and slice definitions).                                             *)
(* Build form: coqc -native-compiler no -q -Q <workdir> "" cp89w_wbq2.v *)
(* ===================================================================== *)

From Stdlib Require Import Arith Bool List.
Require Import cp89w_wbq0.

Lemma cp89w_wbchk_e2 : cp89w_wbchk cp89w_e2 = true.
Proof. vm_compute. reflexivity. Qed.
