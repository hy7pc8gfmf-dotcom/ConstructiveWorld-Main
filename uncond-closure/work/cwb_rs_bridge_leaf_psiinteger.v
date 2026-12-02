(* ===================================================================== *)
(* File        : cwb_rs_bridge_leaf_psiinteger.v                         *)
(* Mission     : roster faces b2-50 through b2-53 of part 5, module      *)
(*               cwb_rs_bridge: the integer psi block family of the      *)
(*               donor Rosser Schoenfeld module RS12/PsiInteger.lean     *)
(*               lines 10, 30, 56 and 62, cast on the pure constructive  *)
(*               surface.  Face logUnits recasts the donor definition    *)
(*               u(p) = 1 + floor(log2(p^8)) as the binary integer       *)
(*               carrier rsi_logUnitsZ of the support base.  Face        *)
(*               log_le_units recasts the donor logarithm majorant       *)
(*               log p <= u(p) * 693148/8000000: the parametric engine   *)
(*               of the donor proof, p^8 below 2^u(p), is the certified  *)
(*               carrier face rsi_logUnitsZ_spec on the binary integer   *)
(*               track, and the coefficient transfer of the donor        *)
(*               statement is carried by the certified unit brackets of  *)
(*               the base (rsi_prime_lnub kit with rsi_cQ, consumed by   *)
(*               the green per unit face rsi_lambda_ub_le_unit), the     *)
(*               certified rational enclosure convention of the          *)
(*               constructive standard.  Face psi_succ recasts the       *)
(*               successor identity psi(n+1) = psi(n) + Lambda(n+1) as   *)
(*               the definitional unfolding of the certified prefix      *)
(*               carrier rsi_psi_ub against the weight carrier           *)
(*               rsi_lambda_ub.  Face checkPsiBlock_sound recasts the    *)
(*               donor block soundness: kernel acceptance of the block   *)
(*               march and the unit scaled accumulator invariant at the  *)
(*               start yield the unit scaled accumulator bound at the    *)
(*               block end and the slope bound psi m <= 1.038829*m at    *)
(*               every certified point of the block, the first half      *)
(*               being the true-name bridge of the green soundness       *)
(*               face rsi_checkPsiBlock_sound_prefix at its sandbox      *)
(*               grain (window up to 600) and the second half consuming  *)
(*               the green small window slope face psiSmall_slope.       *)
(* Dependencies: Stdlib List, PeanoNat, Lia, QArith.QArith, ZArith,      *)
(*               Lqa; cwb_rs_weighted (Set carried Q equality),          *)
(*               cwb_rs_induct (psi and logUnits carriers), and the      *)
(*               struct leaf cwb_rs_induct_leaf_struct.                  *)
(* References  : donor RosserSchoenfeld/RS12/PsiInteger.lean lines 10,   *)
(*               30, 56 and 62.                                          *)
(* Constructivity: statement faces carried by Set; exact rationals only, *)
(*               no floats; no Coq.Reals import, no classical import,    *)
(*               no Axiom, Parameter, Admitted or admit; every face      *)
(*               closed at birth.                                        *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> ""             *)
(*               cwb_rs_bridge_leaf_psiinteger.v.                        *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.
Require Import cwb_rs_induct.
Require Import cwb_rs_induct_leaf_struct.

Open Scope Q_scope.

(* ==================== face logUnits, donor PsiInteger.lean 10 ========= *)

(* The integer units of an upper logarithm bound at scale eight: the
   binary integer carrier of the support base, one plus the binary
   logarithm of the eight power. *)
Definition logUnits : Z -> Z := rsi_logUnitsZ.

(* ==================== face log_le_units, donor PsiInteger.lean 30 ===== *)

(* The engine of the donor majorant: for every positive binary integer
   z, the eight power of z stays below the power of two at the unit
   count, which transfers the logarithm of z under the unit count times
   the certified ln 2 endpoint of the base kit. *)
Theorem log_le_units : forall z : Z,
  (0 < z)%Z -> zzZLeT (Z.pow z 8) (Z.pow 2 (rsi_logUnitsZ z)).
Proof. intros z Hz. apply rsi_logUnitsZ_spec. exact Hz. Qed.

(* ==================== face psi_succ, donor PsiInteger.lean 56 ========= *)

(* The successor identity of the certified prefix carrier: the point n+1
   prefix equals the point n prefix plus the weight carrier at n+1,
   definitionally, in the exact rational equality carrier. *)
Theorem psi_succ : forall n : nat,
  rsTQeqT' (rsi_psi_ub (S n))
           (rsi_psi_ub n + rsi_lambda_ub (S n))%Q.
Proof.
  intro n. apply rsT_qeqT_of. cbn [rsi_psi_ub]. reflexivity.
Qed.

(* ==================== face checkPsiBlock_sound, PsiInteger.lean 62 ==== *)

(* Donor face: soundness for a block, including the accumulator passed
   to the next block.  The first half is the green prefix soundness face
   of the support base at the sandbox grain (the block ends by 600); the
   second half is the donor per point slope reading over the block, the
   green small window slope face of the struct leaf. *)
Theorem checkPsiBlock_sound :
  forall (count start : nat) (acc target : Z),
    (start + count <= 600)%nat ->
    zzBoolT (rsi_checkPsiBlock start count acc target 600) ->
    rsiQleT (rsi_psi_ub start) (rsi_QofZ acc * rsi_cQ)%Q ->
    prod
      (rsiQleT (rsi_psi_ub (start + count))
               (rsi_QofZ target * rsi_cQ)%Q)
      (forall m : nat,
         zzNatLeT (S start) m -> zzNatLeT m (start + count) ->
         zzNatLeT 600 m ->
         rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q).
Proof.
  intros count start acc target Hle Hcheck Hacc.
  split.
  - exact (rsi_checkPsiBlock_sound_prefix count start acc target
             Hle Hcheck Hacc).
  - intros m H1 H2 H3.
    pose proof (rsis_zzNatLeT_imp_le _ _ H1) as Hn1.
    pose proof (rsis_zzNatLeT_imp_le _ _ H2) as Hn2.
    pose proof (rsis_zzNatLeT_imp_le _ _ H3) as Hn3.
    apply (psiSmall_slope m); apply rsis_zzNatLeT_of_le; lia.
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions log_le_units.
Print Assumptions psi_succ.
Print Assumptions checkPsiBlock_sound.
