(* ======================================================================= *)
(* File        : cwb_skirt_b23.v                                           *)
(* Mission     : certificate-skirt batch 23.  Twenty-five fixed-block      *)
(*               boolean certificates of the period-360360 factorial       *)
(*               floor certificate, translated from the RS12 Lean donor    *)
(*               to Rocq as pure N-carried functions, each face closed by  *)
(*               vm_compute.  The donor face checkFixedBlock               *)
(*               (FixedCheck.lean line 11) walks the window                *)
(*               [start, start + count) and requires, at every n,          *)
(*               negativeFixed n + guard n <= positiveFixed n;             *)
(*               positiveFixed / negativeFixed (FixedCheck.lean lines      *)
(*               5-9) are the positive and negative parts of the signed    *)
(*               weight table factorialWeights (Weights.lean lines 8-142), *)
(*               term by term w * (n / d), and guard n is 1000000 exactly  *)
(*               on 0 < n < 60.  Every window of this batch starts at      *)
(*               142870 or above, so the guard term is zero on the whole   *)
(*               roster; it is kept for donor fidelity.  Roster and donor  *)
(*               line refs: FactorialData04.lean lines 1105 to 1393 at     *)
(*               stride 12 (faces b1-0576 through b1-0600), windows        *)
(*               142870 to 149120, all of width 250.  The arithmetic       *)
(*               carrier is the binary natural N of the stdlib            *)
(*               constructive surface: the checked quantities reach the    *)
(*               10^12 range, where the unary nat of Rocq cannot carry a   *)
(*               kernel judgment through computation at this roster        *)
(*               scale; N.div, N.leb and N.ltb compute the same values     *)
(*               as the donor Nat.div, Nat.ble and Nat.lt forms.           *)
(* Statements  : Set-carried identity type Id with constructor id_refl;    *)
(*               carriers wpos, wneg (list (N * N)), fixed_guard,          *)
(*               pos_fixed, neg_fixed (N -> N), check_fixed_block          *)
(*               (N -> nat -> bool), all pure total functions; judgment    *)
(*               faces, twenty-five in all, factorial_block_142870_143120  *)
(*               _check through factorial_block_148870_149120_check, each  *)
(*               an Example of Id (check_fixed_block lo 250) true closed   *)
(*               by vm_compute and named exactly as its donor faceName.    *)
(*               Every statement face is Set-carried: zero statement-level *)
(*               Prop declarations, no assumption command of any kind, no  *)
(*               opaque placeholder anywhere, every face closed at birth.  *)
(* Dependencies: Stdlib NArith List only; no Coq.Reals import, no          *)
(*               classical import, no axiom, no parameter, no admission.   *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> "" cwb_skirt_b23.v *)
(* ======================================================================= *)

From Stdlib Require Import NArith List.
Import ListNotations.

(* Set-carried identity type: the statement carrier of every face below. *)
(* Statement faces live in Set, never in a fresh statement-level Prop.   *)

Inductive Id {A : Type} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* Positive part of factorialWeights: 65 entries (d, w), w > 0, in the    *)
(* donor order of Weights.lean lines 8-142.                              *)
Definition wpos : list (N * N) := [
  (1%N, 1000000%N); (6%N, 1000000%N); (10%N, 1000000%N); (14%N, 1000000%N); (15%N, 1000000%N);
  (21%N, 1000000%N); (22%N, 1000000%N); (26%N, 1000000%N); (35%N, 1000000%N); (36%N, 1000000%N);
  (39%N, 205578%N); (40%N, 794422%N); (55%N, 1000000%N); (65%N, 1000000%N); (88%N, 483312%N);
  (90%N, 1000000%N); (91%N, 2000000%N); (99%N, 1000000%N); (117%N, 311110%N); (120%N, 1091269%N);
  (126%N, 3000000%N); (140%N, 386522%N); (143%N, 1613478%N); (168%N, 1277734%N); (210%N, 5205578%N);
  (220%N, 3402378%N); (260%N, 1000000%N); (264%N, 516688%N); (280%N, 193009%N); (308%N, 219841%N);
  (312%N, 1369003%N); (315%N, 1205578%N); (330%N, 2607957%N); (390%N, 732601%N); (396%N, 191622%N);
  (462%N, 2588360%N); (468%N, 1000000%N); (504%N, 487053%N); (520%N, 1000000%N); (546%N, 4234004%N);
  (572%N, 373953%N); (585%N, 155368%N); (693%N, 1000000%N); (728%N, 1794422%N); (770%N, 1066094%N);
  (780%N, 1236301%N); (792%N, 619635%N); (819%N, 894468%N); (910%N, 1101056%N); (924%N, 264640%N);
  (1155%N, 633527%N); (1260%N, 1502425%N); (1287%N, 1063371%N); (1320%N, 929259%N); (1365%N, 1805477%N);
  (1386%N, 45745%N); (1430%N, 848487%N); (1980%N, 73427%N); (2002%N, 3207271%N); (2520%N, 218627%N);
  (2574%N, 91909%N); (3080%N, 1167780%N); (3465%N, 427269%N); (8008%N, 177542%N); (10920%N, 2466174%N)
].

(* Negative part of factorialWeights, magnitudes: 69 entries (d, |w|),    *)
(* w < 0, in the donor order of Weights.lean lines 8-142.                *)
Definition wneg : list (N * N) := [
  (2%N, 1000000%N); (3%N, 1000000%N); (5%N, 1000000%N); (7%N, 1000000%N); (11%N, 1000000%N);
  (13%N, 1000000%N); (18%N, 1000000%N); (20%N, 1000000%N); (24%N, 1000000%N); (30%N, 2000000%N);
  (42%N, 2000000%N); (44%N, 1000000%N); (63%N, 1000000%N); (70%N, 2000000%N); (78%N, 205578%N);
  (84%N, 277734%N); (104%N, 794422%N); (105%N, 2205578%N); (110%N, 2402378%N); (130%N, 2000000%N);
  (154%N, 219841%N); (156%N, 574581%N); (165%N, 1000000%N); (180%N, 483312%N); (182%N, 2000000%N);
  (195%N, 394321%N); (198%N, 1811257%N); (231%N, 2000000%N); (234%N, 196800%N); (252%N, 2722266%N);
  (273%N, 2205578%N); (286%N, 987431%N); (360%N, 1402378%N); (385%N, 718645%N); (420%N, 108788%N);
  (429%N, 819056%N); (440%N, 3277734%N); (455%N, 2000000%N); (495%N, 75412%N); (616%N, 1466477%N);
  (630%N, 4296847%N); (660%N, 2519652%N); (840%N, 2562012%N); (1001%N, 3172687%N); (1092%N, 1939152%N);
  (1540%N, 2707420%N); (1560%N, 1955096%N); (1638%N, 523470%N); (2145%N, 701158%N); (2310%N, 597013%N);
  (2730%N, 3063059%N); (2772%N, 43821%N); (3640%N, 2616536%N); (3960%N, 1589734%N); (4095%N, 298593%N);
  (4290%N, 1006349%N); (6006%N, 1836980%N); (6435%N, 234346%N); (6552%N, 434282%N); (12870%N, 428428%N);
  (18018%N, 870478%N); (20020%N, 587950%N); (27720%N, 1220010%N); (40040%N, 1327486%N); (45045%N, 1373945%N);
  (72072%N, 1595971%N); (120120%N, 1522774%N); (180180%N, 1088091%N); (360360%N, 3387801%N)
].

(* The donor guard term: 1000000 exactly on 0 < n < 60. *)
Definition fixed_guard (n : N) : N :=
  if andb (N.ltb 0%N n) (N.ltb n 60%N) then 1000000%N else 0%N.

(* Sum of w * (n / d) over the positive entries. *)
Definition pos_fixed (n : N) : N :=
  fold_right (fun dw acc => N.add (N.mul (snd dw) (N.div n (fst dw))) acc) 0%N wpos.

(* Sum of |w| * (n / d) over the negative entries. *)
Definition neg_fixed (n : N) : N :=
  fold_right (fun dw acc => N.add (N.mul (snd dw) (N.div n (fst dw))) acc) 0%N wneg.

(* The donor checkFixedBlock: at each n of the window, the negative part *)
(* plus the guard stays at or below the positive part.                   *)
Fixpoint check_fixed_block (start : N) (count : nat) : bool :=
  match count with
  | O => true
  | S count' =>
      andb (N.leb (N.add (neg_fixed start) (fixed_guard start)) (pos_fixed start))
           (check_fixed_block (N.succ start) count')
  end.

(* ==================== batch 23 skirt faces ==================== *)

(* One Example per roster face, named exactly as the donor faceName,     *)
(* over the exact donor judgment check_fixed_block <lo> 250.  Each proof *)
(* is vm_compute on the judgment followed by the identity constructor;   *)
(* the kernel rechecks the computation at Qed.                           *)

(* Block face factorial_block_142870_143120_check, donor FactorialData04.lean line 1105 (b1-0576). *)
Example factorial_block_142870_143120_check : Id (check_fixed_block 142870%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_143120_143370_check, donor FactorialData04.lean line 1117 (b1-0577). *)
Example factorial_block_143120_143370_check : Id (check_fixed_block 143120%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_143370_143620_check, donor FactorialData04.lean line 1129 (b1-0578). *)
Example factorial_block_143370_143620_check : Id (check_fixed_block 143370%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_143620_143870_check, donor FactorialData04.lean line 1141 (b1-0579). *)
Example factorial_block_143620_143870_check : Id (check_fixed_block 143620%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_143870_144120_check, donor FactorialData04.lean line 1153 (b1-0580). *)
Example factorial_block_143870_144120_check : Id (check_fixed_block 143870%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_144120_144370_check, donor FactorialData04.lean line 1165 (b1-0581). *)
Example factorial_block_144120_144370_check : Id (check_fixed_block 144120%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_144370_144620_check, donor FactorialData04.lean line 1177 (b1-0582). *)
Example factorial_block_144370_144620_check : Id (check_fixed_block 144370%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_144620_144870_check, donor FactorialData04.lean line 1189 (b1-0583). *)
Example factorial_block_144620_144870_check : Id (check_fixed_block 144620%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_144870_145120_check, donor FactorialData04.lean line 1201 (b1-0584). *)
Example factorial_block_144870_145120_check : Id (check_fixed_block 144870%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_145120_145370_check, donor FactorialData04.lean line 1213 (b1-0585). *)
Example factorial_block_145120_145370_check : Id (check_fixed_block 145120%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_145370_145620_check, donor FactorialData04.lean line 1225 (b1-0586). *)
Example factorial_block_145370_145620_check : Id (check_fixed_block 145370%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_145620_145870_check, donor FactorialData04.lean line 1237 (b1-0587). *)
Example factorial_block_145620_145870_check : Id (check_fixed_block 145620%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_145870_146120_check, donor FactorialData04.lean line 1249 (b1-0588). *)
Example factorial_block_145870_146120_check : Id (check_fixed_block 145870%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_146120_146370_check, donor FactorialData04.lean line 1261 (b1-0589). *)
Example factorial_block_146120_146370_check : Id (check_fixed_block 146120%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_146370_146620_check, donor FactorialData04.lean line 1273 (b1-0590). *)
Example factorial_block_146370_146620_check : Id (check_fixed_block 146370%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_146620_146870_check, donor FactorialData04.lean line 1285 (b1-0591). *)
Example factorial_block_146620_146870_check : Id (check_fixed_block 146620%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_146870_147120_check, donor FactorialData04.lean line 1297 (b1-0592). *)
Example factorial_block_146870_147120_check : Id (check_fixed_block 146870%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_147120_147370_check, donor FactorialData04.lean line 1309 (b1-0593). *)
Example factorial_block_147120_147370_check : Id (check_fixed_block 147120%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_147370_147620_check, donor FactorialData04.lean line 1321 (b1-0594). *)
Example factorial_block_147370_147620_check : Id (check_fixed_block 147370%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_147620_147870_check, donor FactorialData04.lean line 1333 (b1-0595). *)
Example factorial_block_147620_147870_check : Id (check_fixed_block 147620%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_147870_148120_check, donor FactorialData04.lean line 1345 (b1-0596). *)
Example factorial_block_147870_148120_check : Id (check_fixed_block 147870%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_148120_148370_check, donor FactorialData04.lean line 1357 (b1-0597). *)
Example factorial_block_148120_148370_check : Id (check_fixed_block 148120%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_148370_148620_check, donor FactorialData04.lean line 1369 (b1-0598). *)
Example factorial_block_148370_148620_check : Id (check_fixed_block 148370%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_148620_148870_check, donor FactorialData04.lean line 1381 (b1-0599). *)
Example factorial_block_148620_148870_check : Id (check_fixed_block 148620%N 250) true.
Proof. vm_compute. exact id_refl. Qed.

(* Block face factorial_block_148870_149120_check, donor FactorialData04.lean line 1393 (b1-0600). *)
Example factorial_block_148870_149120_check : Id (check_fixed_block 148870%N 250) true.
Proof. vm_compute. exact id_refl. Qed.
