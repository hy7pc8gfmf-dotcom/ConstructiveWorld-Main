(* ===================================================================== *)
(* File name: cwb_wall_cp89_pin.v                                        *)
(* Mission: the two constant pins of the wall_S_cp89 route B assembly.   *)
(*   The certified tail constant Lplus_cert of the segment leaf sits     *)
(*   below the (2.41) constant 27/26, and the base-swap constant 54/13   *)
(*   sits below six times the certified Mercator under-approximation     *)
(*   ln2_lo of the ln kit; each pin is one kernel comparison at Q grain. *)
(* Statements: cwbw_pin_Lplus_lt_c41u, cwbw_pin_54_13_lt_6ln2.           *)
(* Dependencies: cwb_cp89_lnkit (QltT, id_refl, ln2_lo); leaf_constants  *)
(*   (Lplus_cert, cp89_data_c41u).                                       *)
(* Build form: coqc -native-compiler no -q -Q <workdir> ""               *)
(*   -Q <zero-axiom-leaves dir> "" cwb_wall_cp89_pin.v                   *)
(* ===================================================================== *)
From Stdlib Require Import QArith.QArith.
Require Import cwb_cp89_lnkit.
Require Import leaf_constants.

Local Open Scope Q_scope.

Lemma cwbw_pin_Lplus_lt_c41u : QltT Lplus_cert cp89_data_c41u.
Proof. vm_compute. apply id_refl. Qed.

Lemma cwbw_pin_54_13_lt_6ln2 : QltT (54 # 13)%Q (6 * ln2_lo).
Proof. vm_compute. apply id_refl. Qed.

Print Assumptions cwbw_pin_Lplus_lt_c41u.
Print Assumptions cwbw_pin_54_13_lt_6ln2.
