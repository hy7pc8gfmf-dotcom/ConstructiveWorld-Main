(* ======================================================================= *)
(* File        : cwb_skirt_b26.v                                           *)
(* Mission     : certificate-skirt batch 26.  Rocq translation of the 25   *)
(*               factorial ledger skirt leaves b1-0651 through b1-0675 of  *)
(*               the donor FactorialData05.lean (ref lines 553 through     *)
(*               841, stride 12), together with their donor dependency     *)
(*               closure in FixedCheck.lean lines 5 through 16.  Each      *)
(*               leaf judges a half-open block of 250 consecutive inputs:  *)
(*               for every n of the block, the negative floor mass of n    *)
(*               plus the 1000000 credit held for the band 0 < n < 60      *)
(*               stays within the positive floor mass of n.  The checker   *)
(*               judgment of each block is closed by a vm_compute Example  *)
(*               named exactly as its donor faceName; no axiom, no         *)
(*               admission, every face closed at birth.  Carrier note:     *)
(*               the donor runs its ledger on machine-word naturals; the   *)
(*               unary nat of Rocq at inputs near 167650 gives a           *)
(*               nonterminating-in-practice kernel judgment, so the        *)
(*               ledger interior is carried on the binary naturals N of    *)
(*               the constructive surface with the identical coefficient   *)
(*               and divisor tables, while the block width counter stays   *)
(*               nat.                                                      *)
(* Statements  : carriers Id (Set-carried bool identity), positiveFixed,   *)
(*               negativeFixed (N ledger), checkFixedBlock (N start, nat   *)
(*               count, bool result; pure total functions); faces: the 25  *)
(*               donor check Examples factorial_block_<lo>_<lo+250>_check  *)
(*               for lo = 161400, 161650, 161900, 162150, 162400, 162650,  *)
(*               162900, 163150, 163400, 163650, 163900, 164150, 164400,   *)
(*               164650, 164900, 165150, 165400, 165650, 165900, 166150,   *)
(*               166400, 166650, 166900, 167150, 167400, each closed by    *)
(*               vm_compute.                                               *)
(* Dependencies: From Stdlib Require Import NArith only; N and nat and     *)
(*               bool only, no Coq.Reals, no reals, no Q, zero             *)
(*               statement-level Prop, zero axioms, zero admissions.       *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> "" cwb_skirt_b26.v *)
(* ======================================================================= *)

From Stdlib Require Import NArith.

Local Open Scope N_scope.

(* ==================== Set-carried bool identity ==================== *)

(* The statement carrier of every face below is Set, after the sandbox
   kit practice of cp89_lcm_kit_leaf_ln: an identity type on bool with
   the truth value as the index.  This module declares no
   statement-level Prop. *)

Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ============ N ledger carriers (donor FixedCheck.lean 5-16) ============ *)

(* positiveFixed and negativeFixed are the donor expanded ledger trees,
   copied from FixedCheck.lean lines 6 and 9 with the single mechanical
   substitution Nat. to N. on every operation head; every numeral is
   untouched and every weight is in units of one millionth. *)

Definition positiveFixed (n : N) : N :=
  N.add (N.mul 1000000 (N.div n 1)) (N.add (N.mul 1000000 (N.div n 6)) (N.add (N.mul 1000000 (N.div n 10)) (N.add (N.mul 1000000 (N.div n 14)) (N.add (N.mul 1000000 (N.div n 15)) (N.add (N.mul 1000000 (N.div n 21)) (N.add (N.mul 1000000 (N.div n 22)) (N.add (N.mul 1000000 (N.div n 26)) (N.add (N.mul 1000000 (N.div n 35)) (N.add (N.mul 1000000 (N.div n 36)) (N.add (N.mul 205578 (N.div n 39)) (N.add (N.mul 794422 (N.div n 40)) (N.add (N.mul 1000000 (N.div n 55)) (N.add (N.mul 1000000 (N.div n 65)) (N.add (N.mul 483312 (N.div n 88)) (N.add (N.mul 1000000 (N.div n 90)) (N.add (N.mul 2000000 (N.div n 91)) (N.add (N.mul 1000000 (N.div n 99)) (N.add (N.mul 311110 (N.div n 117)) (N.add (N.mul 1091269 (N.div n 120)) (N.add (N.mul 3000000 (N.div n 126)) (N.add (N.mul 386522 (N.div n 140)) (N.add (N.mul 1613478 (N.div n 143)) (N.add (N.mul 1277734 (N.div n 168)) (N.add (N.mul 5205578 (N.div n 210)) (N.add (N.mul 3402378 (N.div n 220)) (N.add (N.mul 1000000 (N.div n 260)) (N.add (N.mul 516688 (N.div n 264)) (N.add (N.mul 193009 (N.div n 280)) (N.add (N.mul 219841 (N.div n 308)) (N.add (N.mul 1369003 (N.div n 312)) (N.add (N.mul 1205578 (N.div n 315)) (N.add (N.mul 2607957 (N.div n 330)) (N.add (N.mul 732601 (N.div n 390)) (N.add (N.mul 191622 (N.div n 396)) (N.add (N.mul 2588360 (N.div n 462)) (N.add (N.mul 1000000 (N.div n 468)) (N.add (N.mul 487053 (N.div n 504)) (N.add (N.mul 1000000 (N.div n 520)) (N.add (N.mul 4234004 (N.div n 546)) (N.add (N.mul 373953 (N.div n 572)) (N.add (N.mul 155368 (N.div n 585)) (N.add (N.mul 1000000 (N.div n 693)) (N.add (N.mul 1794422 (N.div n 728)) (N.add (N.mul 1066094 (N.div n 770)) (N.add (N.mul 1236301 (N.div n 780)) (N.add (N.mul 619635 (N.div n 792)) (N.add (N.mul 894468 (N.div n 819)) (N.add (N.mul 1101056 (N.div n 910)) (N.add (N.mul 264640 (N.div n 924)) (N.add (N.mul 633527 (N.div n 1155)) (N.add (N.mul 1502425 (N.div n 1260)) (N.add (N.mul 1063371 (N.div n 1287)) (N.add (N.mul 929259 (N.div n 1320)) (N.add (N.mul 1805477 (N.div n 1365)) (N.add (N.mul 45745 (N.div n 1386)) (N.add (N.mul 848487 (N.div n 1430)) (N.add (N.mul 73427 (N.div n 1980)) (N.add (N.mul 3207271 (N.div n 2002)) (N.add (N.mul 218627 (N.div n 2520)) (N.add (N.mul 91909 (N.div n 2574)) (N.add (N.mul 1167780 (N.div n 3080)) (N.add (N.mul 427269 (N.div n 3465)) (N.add (N.mul 177542 (N.div n 8008)) (N.mul 2466174 (N.div n 10920))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

(* negativeFixed, same provenance, FixedCheck.lean line 9. *)

Definition negativeFixed (n : N) : N :=
  N.add (N.mul 1000000 (N.div n 2)) (N.add (N.mul 1000000 (N.div n 3)) (N.add (N.mul 1000000 (N.div n 5)) (N.add (N.mul 1000000 (N.div n 7)) (N.add (N.mul 1000000 (N.div n 11)) (N.add (N.mul 1000000 (N.div n 13)) (N.add (N.mul 1000000 (N.div n 18)) (N.add (N.mul 1000000 (N.div n 20)) (N.add (N.mul 1000000 (N.div n 24)) (N.add (N.mul 2000000 (N.div n 30)) (N.add (N.mul 2000000 (N.div n 42)) (N.add (N.mul 1000000 (N.div n 44)) (N.add (N.mul 1000000 (N.div n 63)) (N.add (N.mul 2000000 (N.div n 70)) (N.add (N.mul 205578 (N.div n 78)) (N.add (N.mul 277734 (N.div n 84)) (N.add (N.mul 794422 (N.div n 104)) (N.add (N.mul 2205578 (N.div n 105)) (N.add (N.mul 2402378 (N.div n 110)) (N.add (N.mul 2000000 (N.div n 130)) (N.add (N.mul 219841 (N.div n 154)) (N.add (N.mul 574581 (N.div n 156)) (N.add (N.mul 1000000 (N.div n 165)) (N.add (N.mul 483312 (N.div n 180)) (N.add (N.mul 2000000 (N.div n 182)) (N.add (N.mul 394321 (N.div n 195)) (N.add (N.mul 1811257 (N.div n 198)) (N.add (N.mul 2000000 (N.div n 231)) (N.add (N.mul 196800 (N.div n 234)) (N.add (N.mul 2722266 (N.div n 252)) (N.add (N.mul 2205578 (N.div n 273)) (N.add (N.mul 987431 (N.div n 286)) (N.add (N.mul 1402378 (N.div n 360)) (N.add (N.mul 718645 (N.div n 385)) (N.add (N.mul 108788 (N.div n 420)) (N.add (N.mul 819056 (N.div n 429)) (N.add (N.mul 3277734 (N.div n 440)) (N.add (N.mul 2000000 (N.div n 455)) (N.add (N.mul 75412 (N.div n 495)) (N.add (N.mul 1466477 (N.div n 616)) (N.add (N.mul 4296847 (N.div n 630)) (N.add (N.mul 2519652 (N.div n 660)) (N.add (N.mul 2562012 (N.div n 840)) (N.add (N.mul 3172687 (N.div n 1001)) (N.add (N.mul 1939152 (N.div n 1092)) (N.add (N.mul 2707420 (N.div n 1540)) (N.add (N.mul 1955096 (N.div n 1560)) (N.add (N.mul 523470 (N.div n 1638)) (N.add (N.mul 701158 (N.div n 2145)) (N.add (N.mul 597013 (N.div n 2310)) (N.add (N.mul 3063059 (N.div n 2730)) (N.add (N.mul 43821 (N.div n 2772)) (N.add (N.mul 2616536 (N.div n 3640)) (N.add (N.mul 1589734 (N.div n 3960)) (N.add (N.mul 298593 (N.div n 4095)) (N.add (N.mul 1006349 (N.div n 4290)) (N.add (N.mul 1836980 (N.div n 6006)) (N.add (N.mul 234346 (N.div n 6435)) (N.add (N.mul 434282 (N.div n 6552)) (N.add (N.mul 428428 (N.div n 12870)) (N.add (N.mul 870478 (N.div n 18018)) (N.add (N.mul 587950 (N.div n 20020)) (N.add (N.mul 1220010 (N.div n 27720)) (N.add (N.mul 1327486 (N.div n 40040)) (N.add (N.mul 1373945 (N.div n 45045)) (N.add (N.mul 1595971 (N.div n 72072)) (N.add (N.mul 1522774 (N.div n 120120)) (N.add (N.mul 1088091 (N.div n 180180)) (N.mul 3387801 (N.div n 360360))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).


(* checkFixedBlock, the donor block checker of FixedCheck.lean lines 11
   through 16 with the same N interior and a nat counter: at each of
   count consecutive inputs beginning at start, N.leb judges negative
   mass plus band credit against positive mass, and the walk continues
   to the next input.  N division, comparison and addition on these
   inputs compute the same values as the donor nat forms. *)

Fixpoint checkFixedBlock (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb
        (N.leb
           (N.add (negativeFixed start)
              (if andb (N.ltb 0 start) (N.ltb start 60)
               then 1000000
               else 0))
           (positiveFixed start))
        (checkFixedBlock (start + 1) count')
  end.

(* ==================== batch 26 skirt faces ==================== *)

(* One Example per donor leaf, named exactly as the donor faceName,
   over the exact donor judgment checkFixedBlock <lo> 250.  Each proof
   is vm_compute on the judgment followed by the identity constructor;
   the kernel rechecks the computation at Qed. *)

(* Block face factorial_block_161400_161650_check, donor FactorialData05.lean line 553. *)
Example factorial_block_161400_161650_check : Id (checkFixedBlock 161400 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_161650_161900_check, donor FactorialData05.lean line 565. *)
Example factorial_block_161650_161900_check : Id (checkFixedBlock 161650 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_161900_162150_check, donor FactorialData05.lean line 577. *)
Example factorial_block_161900_162150_check : Id (checkFixedBlock 161900 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_162150_162400_check, donor FactorialData05.lean line 589. *)
Example factorial_block_162150_162400_check : Id (checkFixedBlock 162150 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_162400_162650_check, donor FactorialData05.lean line 601. *)
Example factorial_block_162400_162650_check : Id (checkFixedBlock 162400 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_162650_162900_check, donor FactorialData05.lean line 613. *)
Example factorial_block_162650_162900_check : Id (checkFixedBlock 162650 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_162900_163150_check, donor FactorialData05.lean line 625. *)
Example factorial_block_162900_163150_check : Id (checkFixedBlock 162900 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_163150_163400_check, donor FactorialData05.lean line 637. *)
Example factorial_block_163150_163400_check : Id (checkFixedBlock 163150 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_163400_163650_check, donor FactorialData05.lean line 649. *)
Example factorial_block_163400_163650_check : Id (checkFixedBlock 163400 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_163650_163900_check, donor FactorialData05.lean line 661. *)
Example factorial_block_163650_163900_check : Id (checkFixedBlock 163650 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_163900_164150_check, donor FactorialData05.lean line 673. *)
Example factorial_block_163900_164150_check : Id (checkFixedBlock 163900 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_164150_164400_check, donor FactorialData05.lean line 685. *)
Example factorial_block_164150_164400_check : Id (checkFixedBlock 164150 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_164400_164650_check, donor FactorialData05.lean line 697. *)
Example factorial_block_164400_164650_check : Id (checkFixedBlock 164400 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_164650_164900_check, donor FactorialData05.lean line 709. *)
Example factorial_block_164650_164900_check : Id (checkFixedBlock 164650 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_164900_165150_check, donor FactorialData05.lean line 721. *)
Example factorial_block_164900_165150_check : Id (checkFixedBlock 164900 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_165150_165400_check, donor FactorialData05.lean line 733. *)
Example factorial_block_165150_165400_check : Id (checkFixedBlock 165150 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_165400_165650_check, donor FactorialData05.lean line 745. *)
Example factorial_block_165400_165650_check : Id (checkFixedBlock 165400 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_165650_165900_check, donor FactorialData05.lean line 757. *)
Example factorial_block_165650_165900_check : Id (checkFixedBlock 165650 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_165900_166150_check, donor FactorialData05.lean line 769. *)
Example factorial_block_165900_166150_check : Id (checkFixedBlock 165900 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_166150_166400_check, donor FactorialData05.lean line 781. *)
Example factorial_block_166150_166400_check : Id (checkFixedBlock 166150 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_166400_166650_check, donor FactorialData05.lean line 793. *)
Example factorial_block_166400_166650_check : Id (checkFixedBlock 166400 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_166650_166900_check, donor FactorialData05.lean line 805. *)
Example factorial_block_166650_166900_check : Id (checkFixedBlock 166650 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_166900_167150_check, donor FactorialData05.lean line 817. *)
Example factorial_block_166900_167150_check : Id (checkFixedBlock 166900 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_167150_167400_check, donor FactorialData05.lean line 829. *)
Example factorial_block_167150_167400_check : Id (checkFixedBlock 167150 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_167400_167650_check, donor FactorialData05.lean line 841. *)
Example factorial_block_167400_167650_check : Id (checkFixedBlock 167400 250) true.
Proof. vm_compute. exact id_refl. Qed.

