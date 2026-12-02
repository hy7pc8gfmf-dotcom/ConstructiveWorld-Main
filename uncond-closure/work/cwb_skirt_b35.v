(* ====================================================================== *)
(* File        : cwb_skirt_b35.v                                          *)
(* Mission     : certificate-skirt batch 35.  Rocq translation of the 25  *)
(*               factorial witness-skirt leaves b1-0876 through b1-0900   *)
(*               of the donor FactorialData07.lean (check-theorem ref     *)
(*               lines 349 through 637, stride 12), together with their   *)
(*               donor dependency closure in FixedCheck.lean: the signed  *)
(*               weight tables positiveFixed (line 6, 65 divisor terms)  *)
(*               and negativeFixed (line 9, 69 divisor terms), and the   *)
(*               block checker checkFixedBlock (lines 11 through 16).     *)
(*               Each leaf judges a half-open block of 250 consecutive    *)
(*               inputs [start, start+250): at every input the negative   *)
(*               weight part plus the small-input bonus (1000000 when     *)
(*               0 < n < 60) must stay at or below the positive weight    *)
(*               part.  Every input of batch 35 lies in [217210, 223460), *)
(*               far above 60, so the bonus arm is inert on every input   *)
(*               of every block, exactly as in the donor check.  The      *)
(*               checker judgment of each block is closed by a            *)
(*               vm_compute Example named exactly as its donor faceName;  *)
(*               no axiom, no admission, every face closed at birth.      *)
(*               Carrier note: the donor runs its ledger on               *)
(*               arbitrary-precision naturals; the unary nat of Rocq at   *)
(*               products of million-scale coefficients with quotients    *)
(*               near 2.2e5 reaches about 3.6e11, a                       *)
(*               nonterminating-in-practice kernel judgment, so the       *)
(*               ledger interior is carried on the binary naturals N of   *)
(*               the constructive surface with the identical coefficient  *)
(*               and divisor tables, while the block counter stays unary  *)
(*               on nat exactly as the donor Nat.succ walk, the recursion *)
(*               structural on that counter.                              *)
(* Statements  : carriers Id (Set-carried bool identity), positiveFixed,  *)
(*               negativeFixed, checkFixedNat, checkFixedBlock (N start,  *)
(*               N count; pure total functions); faces: the 25 donor      *)
(*               check Examples                                           *)
(*               factorial_block_217210_217460_check, factorial_block_217460_217710_check, factorial_block_217710_217960_check, factorial_block_217960_218210_check, factorial_block_218210_218460_check *)
(*               factorial_block_218460_218710_check, factorial_block_218710_218960_check, factorial_block_218960_219210_check, factorial_block_219210_219460_check, factorial_block_219460_219710_check *)
(*               factorial_block_219710_219960_check, factorial_block_219960_220210_check, factorial_block_220210_220460_check, factorial_block_220460_220710_check, factorial_block_220710_220960_check *)
(*               factorial_block_220960_221210_check, factorial_block_221210_221460_check, factorial_block_221460_221710_check, factorial_block_221710_221960_check, factorial_block_221960_222210_check *)
(*               factorial_block_222210_222460_check, factorial_block_222460_222710_check, factorial_block_222710_222960_check, factorial_block_222960_223210_check, factorial_block_223210_223460_check *)
(*               each closed by vm_compute.                               *)
(* Dependencies: From Stdlib Require Import NArith only; N and bool only, *)
(*               no Coq.Reals, no reals, no Q, zero statement-level Prop, *)
(*               zero axioms, zero admissions.                            *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> ""             *)
(*               cwb_skirt_b35.v                                          *)
(* ====================================================================== *)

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

(* ========== factorial weight ledger carriers (donor FixedCheck.lean 5-16) ========== *)

(* positiveFixed, the positive weight part of FixedCheck.lean line 6
   with the identical coefficient and divisor table over N: the sum of
   65 terms coef * (n / d). *)

Definition positiveFixed (n : N) : N :=
  1000000 * (n / 1) +
  (1000000 * (n / 6) +
  (1000000 * (n / 10) +
  (1000000 * (n / 14) +
  (1000000 * (n / 15) +
  (1000000 * (n / 21) +
  (1000000 * (n / 22) +
  (1000000 * (n / 26) +
  (1000000 * (n / 35) +
  (1000000 * (n / 36) +
  (205578 * (n / 39) +
  (794422 * (n / 40) +
  (1000000 * (n / 55) +
  (1000000 * (n / 65) +
  (483312 * (n / 88) +
  (1000000 * (n / 90) +
  (2000000 * (n / 91) +
  (1000000 * (n / 99) +
  (311110 * (n / 117) +
  (1091269 * (n / 120) +
  (3000000 * (n / 126) +
  (386522 * (n / 140) +
  (1613478 * (n / 143) +
  (1277734 * (n / 168) +
  (5205578 * (n / 210) +
  (3402378 * (n / 220) +
  (1000000 * (n / 260) +
  (516688 * (n / 264) +
  (193009 * (n / 280) +
  (219841 * (n / 308) +
  (1369003 * (n / 312) +
  (1205578 * (n / 315) +
  (2607957 * (n / 330) +
  (732601 * (n / 390) +
  (191622 * (n / 396) +
  (2588360 * (n / 462) +
  (1000000 * (n / 468) +
  (487053 * (n / 504) +
  (1000000 * (n / 520) +
  (4234004 * (n / 546) +
  (373953 * (n / 572) +
  (155368 * (n / 585) +
  (1000000 * (n / 693) +
  (1794422 * (n / 728) +
  (1066094 * (n / 770) +
  (1236301 * (n / 780) +
  (619635 * (n / 792) +
  (894468 * (n / 819) +
  (1101056 * (n / 910) +
  (264640 * (n / 924) +
  (633527 * (n / 1155) +
  (1502425 * (n / 1260) +
  (1063371 * (n / 1287) +
  (929259 * (n / 1320) +
  (1805477 * (n / 1365) +
  (45745 * (n / 1386) +
  (848487 * (n / 1430) +
  (73427 * (n / 1980) +
  (3207271 * (n / 2002) +
  (218627 * (n / 2520) +
  (91909 * (n / 2574) +
  (1167780 * (n / 3080) +
  (427269 * (n / 3465) +
  (177542 * (n / 8008) +
  (2466174 * (n / 10920))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

(* negativeFixed, the negative weight part of FixedCheck.lean line 9
   with the identical coefficient and divisor table over N: the sum of
   69 terms coef * (n / d). *)

Definition negativeFixed (n : N) : N :=
  1000000 * (n / 2) +
  (1000000 * (n / 3) +
  (1000000 * (n / 5) +
  (1000000 * (n / 7) +
  (1000000 * (n / 11) +
  (1000000 * (n / 13) +
  (1000000 * (n / 18) +
  (1000000 * (n / 20) +
  (1000000 * (n / 24) +
  (2000000 * (n / 30) +
  (2000000 * (n / 42) +
  (1000000 * (n / 44) +
  (1000000 * (n / 63) +
  (2000000 * (n / 70) +
  (205578 * (n / 78) +
  (277734 * (n / 84) +
  (794422 * (n / 104) +
  (2205578 * (n / 105) +
  (2402378 * (n / 110) +
  (2000000 * (n / 130) +
  (219841 * (n / 154) +
  (574581 * (n / 156) +
  (1000000 * (n / 165) +
  (483312 * (n / 180) +
  (2000000 * (n / 182) +
  (394321 * (n / 195) +
  (1811257 * (n / 198) +
  (2000000 * (n / 231) +
  (196800 * (n / 234) +
  (2722266 * (n / 252) +
  (2205578 * (n / 273) +
  (987431 * (n / 286) +
  (1402378 * (n / 360) +
  (718645 * (n / 385) +
  (108788 * (n / 420) +
  (819056 * (n / 429) +
  (3277734 * (n / 440) +
  (2000000 * (n / 455) +
  (75412 * (n / 495) +
  (1466477 * (n / 616) +
  (4296847 * (n / 630) +
  (2519652 * (n / 660) +
  (2562012 * (n / 840) +
  (3172687 * (n / 1001) +
  (1939152 * (n / 1092) +
  (2707420 * (n / 1540) +
  (1955096 * (n / 1560) +
  (523470 * (n / 1638) +
  (701158 * (n / 2145) +
  (597013 * (n / 2310) +
  (3063059 * (n / 2730) +
  (43821 * (n / 2772) +
  (2616536 * (n / 3640) +
  (1589734 * (n / 3960) +
  (298593 * (n / 4095) +
  (1006349 * (n / 4290) +
  (1836980 * (n / 6006) +
  (234346 * (n / 6435) +
  (434282 * (n / 6552) +
  (428428 * (n / 12870) +
  (870478 * (n / 18018) +
  (587950 * (n / 20020) +
  (1220010 * (n / 27720) +
  (1327486 * (n / 40040) +
  (1373945 * (n / 45045) +
  (1595971 * (n / 72072) +
  (1522774 * (n / 120120) +
  (1088091 * (n / 180180) +
  (3387801 * (n / 360360))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

(* checkFixedBlock, the donor block checker of FixedCheck.lean lines 11
   through 16 with the same N interior: at each input require
   negativeFixed start + (1000000 when 0 < start < 60, else 0) to stay
   at or below positiveFixed start, advance the input by one, and
   continue; the zero counter closes the block with true.  The counter
   walk stays unary on nat exactly as the donor Nat.succ walk, while
   the interior arithmetic and the block endpoints are carried on N. *)

Fixpoint checkFixedNat (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb
        (N.leb (negativeFixed start +
                 (if andb (N.ltb 0 start) (N.ltb start 60)
                  then 1000000
                  else 0))
               (positiveFixed start))
        (checkFixedNat (start + 1) count')
  end.

Definition checkFixedBlock (start count : N) : bool :=
  checkFixedNat start (N.to_nat count).

(* ==================== batch 35 skirt faces ==================== *)

(* One Example per donor leaf, named exactly as the donor faceName, over
   the exact donor judgment checkFixedBlock <start> 250.  Each proof is
   vm_compute on the judgment followed by the identity constructor; the
   kernel rechecks the computation at Qed. *)

(* Face b1-0876, inputs [217210, 217460), donor FactorialData07.lean line 349. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_217210_217460_check : Id (checkFixedBlock 217210 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0877, inputs [217460, 217710), donor FactorialData07.lean line 361. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_217460_217710_check : Id (checkFixedBlock 217460 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0878, inputs [217710, 217960), donor FactorialData07.lean line 373. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_217710_217960_check : Id (checkFixedBlock 217710 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0879, inputs [217960, 218210), donor FactorialData07.lean line 385. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_217960_218210_check : Id (checkFixedBlock 217960 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0880, inputs [218210, 218460), donor FactorialData07.lean line 397. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_218210_218460_check : Id (checkFixedBlock 218210 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0881, inputs [218460, 218710), donor FactorialData07.lean line 409. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_218460_218710_check : Id (checkFixedBlock 218460 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0882, inputs [218710, 218960), donor FactorialData07.lean line 421. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_218710_218960_check : Id (checkFixedBlock 218710 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0883, inputs [218960, 219210), donor FactorialData07.lean line 433. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_218960_219210_check : Id (checkFixedBlock 218960 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0884, inputs [219210, 219460), donor FactorialData07.lean line 445. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_219210_219460_check : Id (checkFixedBlock 219210 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0885, inputs [219460, 219710), donor FactorialData07.lean line 457. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_219460_219710_check : Id (checkFixedBlock 219460 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0886, inputs [219710, 219960), donor FactorialData07.lean line 469. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_219710_219960_check : Id (checkFixedBlock 219710 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0887, inputs [219960, 220210), donor FactorialData07.lean line 481. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_219960_220210_check : Id (checkFixedBlock 219960 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0888, inputs [220210, 220460), donor FactorialData07.lean line 493. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_220210_220460_check : Id (checkFixedBlock 220210 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0889, inputs [220460, 220710), donor FactorialData07.lean line 505. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_220460_220710_check : Id (checkFixedBlock 220460 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0890, inputs [220710, 220960), donor FactorialData07.lean line 517. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_220710_220960_check : Id (checkFixedBlock 220710 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0891, inputs [220960, 221210), donor FactorialData07.lean line 529. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_220960_221210_check : Id (checkFixedBlock 220960 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0892, inputs [221210, 221460), donor FactorialData07.lean line 541. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_221210_221460_check : Id (checkFixedBlock 221210 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0893, inputs [221460, 221710), donor FactorialData07.lean line 553. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_221460_221710_check : Id (checkFixedBlock 221460 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0894, inputs [221710, 221960), donor FactorialData07.lean line 565. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_221710_221960_check : Id (checkFixedBlock 221710 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0895, inputs [221960, 222210), donor FactorialData07.lean line 577. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_221960_222210_check : Id (checkFixedBlock 221960 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0896, inputs [222210, 222460), donor FactorialData07.lean line 589. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_222210_222460_check : Id (checkFixedBlock 222210 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0897, inputs [222460, 222710), donor FactorialData07.lean line 601. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_222460_222710_check : Id (checkFixedBlock 222460 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0898, inputs [222710, 222960), donor FactorialData07.lean line 613. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_222710_222960_check : Id (checkFixedBlock 222710 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0899, inputs [222960, 223210), donor FactorialData07.lean line 625. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_222960_223210_check : Id (checkFixedBlock 222960 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Face b1-0900, inputs [223210, 223460), donor FactorialData07.lean line 637. *)
(* Exact kernel verification of this fixed leaf of 250 inputs. *)
Example factorial_block_223210_223460_check : Id (checkFixedBlock 223210 250) true.
Proof. vm_compute. exact id_refl. Qed.

