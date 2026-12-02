(* ======================================================================= *)
(* File        : cwb_skirt_b19.v                                          *)
(* Mission     : certificate-skirt batch 19 of the Rosser-Schoenfeld      *)
(*               factorial fixed-block leaves, cast into one Rocq module.  *)
(*               Each donor leaf certifies one fixed window of the         *)
(*               floor-sum skirt of the factorial weights: for every n in  *)
(*               the window the negative floor sum plus the small-window   *)
(*               uplift stays below the positive floor sum, which is the   *)
(*               skirt bound 0 <= floorNumerator factorialWeights n once   *)
(*               n >= 60.  Batch 19 holds eight 250-wide windows           *)
(*               118090 .. 120090, the 30-wide cap window                  *)
(*               120090 .. 120120, and sixteen 250-wide windows            *)
(*               120120 .. 124120 opening the fourth donor data file; the  *)
(*               30-wide cap leaf is why the window width is an explicit   *)
(*               argument of the check here.                               *)
(*               The translation keeps the pure-function check pointwise   *)
(*               (one comparison per n) and states every face over nat,    *)
(*               with the arithmetic run on binary N so each judgment      *)
(*               closes by computation.  The tables are extracted from the *)
(*               donor leaf FixedCheck.lean (positiveFixed line 6,         *)
(*               negativeFixed line 9); the 25 faces mirror                *)
(*               FactorialData03.lean lines 1357 to 1453 at windows        *)
(*               118090 .. 120120 and FactorialData04.lean lines 13 to 193 *)
(*               at windows 120120 .. 124120.                              *)
(* Statements  : Set-carried identity type Id with constructor id_refl;    *)
(*               carriers posw, negw, wsum, uplift, possum, negsum,        *)
(*               point_ok, block_loop, check_fixed_block                   *)
(*               (nat -> nat -> bool); faces: the 25 vm_compute Examples   *)
(*               named exactly as the roster faceNames                     *)
(*               factorial_block_118090_118340_check through               *)
(*               factorial_block_123870_124120_check.  Each face is        *)
(*               Id (check_fixed_block start width) true, a Set statement; *)
(*               the vm_compute judgment carries the check and id_refl     *)
(*               discharges it.  No real-number library import, no         *)
(*               classical import, no assumption command of any kind,      *)
(*               no opaque placeholder anywhere.                           *)
(* Dependencies: Stdlib NArith only (constructive binary naturals).        *)
(*               Self-contained: no cast-module requires.                  *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> "" cwb_skirt_b19.v *)
(* ======================================================================= *)

From Stdlib Require Import NArith.

(* ==================== Set-carried identity ==================== *)

(* Statement faces are carried by Set through this identity type *)
(* (S02 convention), never by a statement-level Prop.            *)

Inductive Id {A : Type} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==================== weight tables ==================== *)

(* Positive floor-sum table of the factorial weights, the donor chain *)
(* after the leading 1000000 * (n / 1) term (kept explicit below).    *)
Definition posw : list (N * N) :=
  (6, 1000000)%N ::
  (10, 1000000)%N ::
  (14, 1000000)%N ::
  (15, 1000000)%N ::
  (21, 1000000)%N ::
  (22, 1000000)%N ::
  (26, 1000000)%N ::
  (35, 1000000)%N ::
  (36, 1000000)%N ::
  (39, 205578)%N ::
  (40, 794422)%N ::
  (55, 1000000)%N ::
  (65, 1000000)%N ::
  (88, 483312)%N ::
  (90, 1000000)%N ::
  (91, 2000000)%N ::
  (99, 1000000)%N ::
  (117, 311110)%N ::
  (120, 1091269)%N ::
  (126, 3000000)%N ::
  (140, 386522)%N ::
  (143, 1613478)%N ::
  (168, 1277734)%N ::
  (210, 5205578)%N ::
  (220, 3402378)%N ::
  (260, 1000000)%N ::
  (264, 516688)%N ::
  (280, 193009)%N ::
  (308, 219841)%N ::
  (312, 1369003)%N ::
  (315, 1205578)%N ::
  (330, 2607957)%N ::
  (390, 732601)%N ::
  (396, 191622)%N ::
  (462, 2588360)%N ::
  (468, 1000000)%N ::
  (504, 487053)%N ::
  (520, 1000000)%N ::
  (546, 4234004)%N ::
  (572, 373953)%N ::
  (585, 155368)%N ::
  (693, 1000000)%N ::
  (728, 1794422)%N ::
  (770, 1066094)%N ::
  (780, 1236301)%N ::
  (792, 619635)%N ::
  (819, 894468)%N ::
  (910, 1101056)%N ::
  (924, 264640)%N ::
  (1155, 633527)%N ::
  (1260, 1502425)%N ::
  (1287, 1063371)%N ::
  (1320, 929259)%N ::
  (1365, 1805477)%N ::
  (1386, 45745)%N ::
  (1430, 848487)%N ::
  (1980, 73427)%N ::
  (2002, 3207271)%N ::
  (2520, 218627)%N ::
  (2574, 91909)%N ::
  (3080, 1167780)%N ::
  (3465, 427269)%N ::
  (8008, 177542)%N ::
  (10920, 2466174)%N :: nil.

(* Negative floor-sum table of the factorial weights. *)
Definition negw : list (N * N) :=
  (2, 1000000)%N ::
  (3, 1000000)%N ::
  (5, 1000000)%N ::
  (7, 1000000)%N ::
  (11, 1000000)%N ::
  (13, 1000000)%N ::
  (18, 1000000)%N ::
  (20, 1000000)%N ::
  (24, 1000000)%N ::
  (30, 2000000)%N ::
  (42, 2000000)%N ::
  (44, 1000000)%N ::
  (63, 1000000)%N ::
  (70, 2000000)%N ::
  (78, 205578)%N ::
  (84, 277734)%N ::
  (104, 794422)%N ::
  (105, 2205578)%N ::
  (110, 2402378)%N ::
  (130, 2000000)%N ::
  (154, 219841)%N ::
  (156, 574581)%N ::
  (165, 1000000)%N ::
  (180, 483312)%N ::
  (182, 2000000)%N ::
  (195, 394321)%N ::
  (198, 1811257)%N ::
  (231, 2000000)%N ::
  (234, 196800)%N ::
  (252, 2722266)%N ::
  (273, 2205578)%N ::
  (286, 987431)%N ::
  (360, 1402378)%N ::
  (385, 718645)%N ::
  (420, 108788)%N ::
  (429, 819056)%N ::
  (440, 3277734)%N ::
  (455, 2000000)%N ::
  (495, 75412)%N ::
  (616, 1466477)%N ::
  (630, 4296847)%N ::
  (660, 2519652)%N ::
  (840, 2562012)%N ::
  (1001, 3172687)%N ::
  (1092, 1939152)%N ::
  (1540, 2707420)%N ::
  (1560, 1955096)%N ::
  (1638, 523470)%N ::
  (2145, 701158)%N ::
  (2310, 597013)%N ::
  (2730, 3063059)%N ::
  (2772, 43821)%N ::
  (3640, 2616536)%N ::
  (3960, 1589734)%N ::
  (4095, 298593)%N ::
  (4290, 1006349)%N ::
  (6006, 1836980)%N ::
  (6435, 234346)%N ::
  (6552, 434282)%N ::
  (12870, 428428)%N ::
  (18018, 870478)%N ::
  (20020, 587950)%N ::
  (27720, 1220010)%N ::
  (40040, 1327486)%N ::
  (45045, 1373945)%N ::
  (72072, 1595971)%N ::
  (120120, 1522774)%N ::
  (180180, 1088091)%N ::
  (360360, 3387801)%N :: nil.

(* ==================== pointwise check ==================== *)

(* coefficient times floor(n / d), summed over a table *)
Fixpoint wsum (n : N) (l : list (N * N)) : N :=
  match l with
  | nil => 0%N
  | cons (d, c) t => c * N.div n d + wsum n t
  end.

(* the small-window uplift of the donor check: 1000000 while 0 < n < 60 *)
Definition uplift (n : N) : N :=
  if andb (N.ltb 0%N n) (N.ltb n 60%N) then 1000000%N else 0%N.

(* the two expanded floor sums of the donor fixed leaf *)
Definition possum (n : N) : N := 1000000%N * N.div n 1%N + wsum n posw.
Definition negsum (n : N) : N := wsum n negw.

(* the point condition: negative side plus uplift below positive side *)
Definition point_ok (n : N) : bool :=
  N.leb (negsum n + uplift n) (possum n).

(* scan of one window, one comparison per point *)
Fixpoint block_loop (s : N) (count : nat) : bool :=
  match count with
  | 0%nat => true
  | S c => andb (point_ok s) (block_loop (N.succ s) c)
  end.

(* the block check at a nat start with an explicit window width,
   donor form (the batch holds one 30-wide window among 250-wide ones) *)
Definition check_fixed_block (lo : nat) (width : nat) : bool :=
  block_loop (N.of_nat lo) width.

(* ==================== the 25 batch-19 faces ==================== *)

(* donor b1-0476: FactorialData03.lean:1357 *)
Example factorial_block_118090_118340_check :
    Id (check_fixed_block 118090%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0477: FactorialData03.lean:1369 *)
Example factorial_block_118340_118590_check :
    Id (check_fixed_block 118340%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0478: FactorialData03.lean:1381 *)
Example factorial_block_118590_118840_check :
    Id (check_fixed_block 118590%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0479: FactorialData03.lean:1393 *)
Example factorial_block_118840_119090_check :
    Id (check_fixed_block 118840%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0480: FactorialData03.lean:1405 *)
Example factorial_block_119090_119340_check :
    Id (check_fixed_block 119090%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0481: FactorialData03.lean:1417 *)
Example factorial_block_119340_119590_check :
    Id (check_fixed_block 119340%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0482: FactorialData03.lean:1429 *)
Example factorial_block_119590_119840_check :
    Id (check_fixed_block 119590%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0483: FactorialData03.lean:1441 *)
Example factorial_block_119840_120090_check :
    Id (check_fixed_block 119840%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0484: FactorialData03.lean:1453, the 30-wide cap window *)
Example factorial_block_120090_120120_check :
    Id (check_fixed_block 120090%nat 30%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0485: FactorialData04.lean:13 *)
Example factorial_block_120120_120370_check :
    Id (check_fixed_block 120120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0486: FactorialData04.lean:25 *)
Example factorial_block_120370_120620_check :
    Id (check_fixed_block 120370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0487: FactorialData04.lean:37 *)
Example factorial_block_120620_120870_check :
    Id (check_fixed_block 120620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0488: FactorialData04.lean:49 *)
Example factorial_block_120870_121120_check :
    Id (check_fixed_block 120870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0489: FactorialData04.lean:61 *)
Example factorial_block_121120_121370_check :
    Id (check_fixed_block 121120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0490: FactorialData04.lean:73 *)
Example factorial_block_121370_121620_check :
    Id (check_fixed_block 121370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0491: FactorialData04.lean:85 *)
Example factorial_block_121620_121870_check :
    Id (check_fixed_block 121620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0492: FactorialData04.lean:97 *)
Example factorial_block_121870_122120_check :
    Id (check_fixed_block 121870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0493: FactorialData04.lean:109 *)
Example factorial_block_122120_122370_check :
    Id (check_fixed_block 122120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0494: FactorialData04.lean:121 *)
Example factorial_block_122370_122620_check :
    Id (check_fixed_block 122370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0495: FactorialData04.lean:133 *)
Example factorial_block_122620_122870_check :
    Id (check_fixed_block 122620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0496: FactorialData04.lean:145 *)
Example factorial_block_122870_123120_check :
    Id (check_fixed_block 122870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0497: FactorialData04.lean:157 *)
Example factorial_block_123120_123370_check :
    Id (check_fixed_block 123120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0498: FactorialData04.lean:169 *)
Example factorial_block_123370_123620_check :
    Id (check_fixed_block 123370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0499: FactorialData04.lean:181 *)
Example factorial_block_123620_123870_check :
    Id (check_fixed_block 123620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0500: FactorialData04.lean:193 *)
Example factorial_block_123870_124120_check :
    Id (check_fixed_block 123870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.
