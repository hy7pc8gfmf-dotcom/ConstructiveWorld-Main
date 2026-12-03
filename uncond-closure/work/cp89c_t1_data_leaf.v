(* ===================================================================== *)
(* File name: cp89c_t1_data_leaf                                        *)
(* Mission: the concrete tlT_data record D_cp89 of the Costa Pereira    *)
(*   (1989) Theorem 2 instance, at nat granularity, converted from the   *)
(*   pinned N-side tables of leaf_machine: N = 10^5, N0 = 877, the      *)
(*   omega pair of leaf_constants, the constant lambda pair             *)
(*   (Lminus_cert, Lplus_cert) of the CP89 corollary route, Aup =       *)
(*   [877; 66] and Alo = [17; 19; 439] as the second projections of     *)
(*   a_up and a_lo, and I and J as the (b, c) projections of Ipairs     *)
(*   and Jpairs.  The two boolean input conditions of Theorem 2,        *)
(*   tlT_denoms_ok and tlT_compat_ok, are closed by computation on this *)
(*   record.  The compat boolean's truth rides on the cert pair being   *)
(*   the safe rounding of the self-justified pair of the corollary      *)
(*   route: with constant lambda bounds the data constants satisfy the  *)
(*   fixed-point equations (2.30)/(2.31) identically, and the certified  *)
(*   endpoints of leaf_constants bracket them on both sides; the        *)
(*   machine-checked form of that identity at the tlC constants is      *)
(*   tlC_L_formulas of tlC_corollary1.                                  *)
(* Statement inventory: Definitions cp89c_t1_N, cp89c_t1_N0,            *)
(*   cp89c_t1_Aup, cp89c_t1_Alo, cp89c_t1_I, cp89c_t1_J,                *)
(*   cp89c_t1_lam_plus, cp89c_t1_lam_minus, cp89c_t1_D; conversion pins  *)
(*   cp89c_t1_N_eq, cp89c_t1_N0_eq, cp89c_t1_Aup_eq, cp89c_t1_Alo_eq,    *)
(*   cp89c_t1_I_eq, cp89c_t1_J_eq, cp89c_t1_lists_count; the two input   *)
(*   faces cp89c_t1_denoms_ok, cp89c_t1_compat_ok.                      *)
(* Dependencies: Stdlib QArith List; cwb_cp89_lnkit (Id, id_refl);      *)
(*   tlT_theorem2 (tlT_data, tlT_mkData, tlT_denoms_ok, tlT_compat_ok);  *)
(*   leaf_machine (cp89_data_Nbig, cp89_data_N0, a_up, a_lo, Ipairs,    *)
(*   Jpairs); leaf_constants (cp89_data_omega_plus,                     *)
(*   cp89_data_omega_minus, Lplus_cert, Lminus_cert); tlC_corollary1    *)
(*   (the fixed-point identity reference, per the survey dep list).     *)
(*   No Reals import, no classical import, no assumption command.       *)
(* Build form: coqc -native-compiler no -q                              *)
(*   -Q D:/ComplexAnalysis/attn/r1-cast-20261120/tailchain-20261125 ""   *)
(*   -Q D:/ComplexAnalysis/attn/confluence-base-20261125/zero-axiom-leaves "" *)
(*   -Q D:/ComplexAnalysis/attn/r1-cast-20261120/work ""                *)
(*   D:/ComplexAnalysis/attn/r1-cast-20261120/work/cp89c_t1_data_leaf.v *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List.
Require Import cwb_cp89_lnkit.
Require Import tlT_theorem2.
Require Import leaf_machine.
Require Import leaf_constants.
Require Import tlC_corollary1.

Local Open Scope Q_scope.

(* ==================== the nat-granularity conversion ==================== *)

(* the threshold N = 10^5 and the denominator bound N0 = 877 *)
Definition cp89c_t1_N : nat := N.to_nat cp89_data_Nbig.
Definition cp89c_t1_N0 : nat := N.to_nat cp89_data_N0.

(* the breakpoint lists: the second projections of a_up and a_lo *)
Definition cp89c_t1_Aup : list nat :=
  map (fun p : N * N => N.to_nat (snd p)) a_up.
Definition cp89c_t1_Alo : list nat :=
  map (fun p : N * N => N.to_nat (snd p)) a_lo.

(* the interval pair lists: the (b, c) projections of Ipairs and Jpairs *)
Definition cp89c_t1_I : list (nat * nat) :=
  map (fun sbc : N * N * N =>
         (N.to_nat (snd (fst sbc)), N.to_nat (snd sbc))) Ipairs.
Definition cp89c_t1_J : list (nat * nat) :=
  map (fun sbc : N * N * N =>
         (N.to_nat (snd (fst sbc)), N.to_nat (snd sbc))) Jpairs.

(* the constant lambda pair of the CP89 corollary route: the certified *)
(* endpoints of leaf_constants, read as constant bound functions       *)
Definition cp89c_t1_lam_plus : Q -> Q := fun _ : Q => Lplus_cert.
Definition cp89c_t1_lam_minus : Q -> Q := fun _ : Q => Lminus_cert.

(* the concrete data record of Theorem 2 *)
Definition cp89c_t1_D : tlT_data :=
  tlT_mkData cp89c_t1_N cp89c_t1_N0
    cp89_data_omega_plus cp89_data_omega_minus
    cp89c_t1_lam_plus cp89c_t1_lam_minus
    cp89c_t1_Aup cp89c_t1_Alo cp89c_t1_I cp89c_t1_J.

(* ==================== the conversion pins ==================== *)

(* every converted table is pinned to its literal expectation, so the *)
(* record is readable against the survey's declared data face         *)
Lemma cp89c_t1_N_eq : Id (cp89c_t1_N) (100000 % nat).
Proof. vm_compute. reflexivity. Qed.

Lemma cp89c_t1_N0_eq : Id (cp89c_t1_N0) (877 % nat).
Proof. vm_compute. reflexivity. Qed.

Lemma cp89c_t1_Aup_eq :
  cp89c_t1_Aup = (877 :: 66 :: nil) % nat.
Proof. vm_compute. reflexivity. Qed.

Lemma cp89c_t1_Alo_eq :
  cp89c_t1_Alo = (17 :: 19 :: 439 :: nil) % nat.
Proof. vm_compute. reflexivity. Qed.

Lemma cp89c_t1_I_eq :
  cp89c_t1_I =
  ((67, 126) :: (157, 176) :: (179, 220) :: (223, 275) :: (277, 330) ::
   (359, 429) :: (17, 22) :: (23, 26) :: (29, 35) :: (47, 52) ::
   (59, 65) :: (71, 78) :: (79, 88) :: (191, 210) :: (19, 21) :: nil) %nat
   .
Proof. vm_compute. reflexivity. Qed.

Lemma cp89c_t1_J_eq :
  cp89c_t1_J =
  ((26, 29) :: (65, 71) :: (117, 139) :: (21, 31) :: (33, 61) ::
   (63, 73) :: (84, 103) :: (110, 193) :: (208, 229) :: (242, 271) ::
   (294, 323) :: (325, 373) :: (440, 493) :: (440, 877) :: nil) %nat
   .
Proof. vm_compute. reflexivity. Qed.

(* the table lengths match the pinned 15/14 pair counts of leaf_machine *)
Lemma cp89c_t1_lists_count :
  andb (Nat.eqb (length cp89c_t1_Aup) 2)
       (andb (Nat.eqb (length cp89c_t1_Alo) 3)
             (andb (Nat.eqb (length cp89c_t1_I) 15)
                   (Nat.eqb (length cp89c_t1_J) 14))) = true.
Proof. vm_compute. reflexivity. Qed.

(* ==================== the two input faces of Theorem 2 ==================== *)

(* every denominator is at least 2 and at most N0 = 877, and N >= 2: *)
(* the table maxima are 877 on Aup and on the J second projections,  *)
(* the table minima are 17 on the converted lists                    *)
Lemma cp89c_t1_denoms_ok : Id (tlT_denoms_ok cp89c_t1_D) true.
Proof. vm_compute. reflexivity. Qed.

(* the compat conditions (2.32), (2.33) on the constant lambda pair:  *)
(* L+ <= Lplus_cert on Aup ++ Alo, and on both pair lists             *)
(* Lminus_cert <= L- and L+ <= Lplus_cert.  The cert pair is the safe *)
(* rounding of the self-justified pair of the corollary route; the    *)
(* two computations land inside the rounding margins on either side.  *)
Lemma cp89c_t1_compat_ok : Id (tlT_compat_ok cp89c_t1_D) true.
Proof. vm_compute. reflexivity. Qed.

(* ==================== closure audit ==================== *)

Print Assumptions cp89c_t1_N_eq.
Print Assumptions cp89c_t1_N0_eq.
Print Assumptions cp89c_t1_Aup_eq.
Print Assumptions cp89c_t1_Alo_eq.
Print Assumptions cp89c_t1_I_eq.
Print Assumptions cp89c_t1_J_eq.
Print Assumptions cp89c_t1_lists_count.
Print Assumptions cp89c_t1_denoms_ok.
Print Assumptions cp89c_t1_compat_ok.
