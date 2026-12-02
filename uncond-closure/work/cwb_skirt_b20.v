(* ======================================================================= *)
(* File        : cwb_skirt_b20.v                                          *)
(* Mission     : certificate-skirt batch 20 of the Rosser-Schoenfeld      *)
(*               factorial fixed-block leaves, cast into one Rocq module.  *)
(*               Each donor leaf certifies one fixed window of the         *)
(*               floor-sum skirt of the factorial weights: for every n in  *)
(*               the window the negative floor sum plus the small-window   *)
(*               uplift stays below the positive floor sum, which is the   *)
(*               skirt bound 0 <= floorNumerator factorialWeights n once   *)
(*               n >= 60.  Batch 20 holds twenty-five 250-wide windows     *)
(*               124120 .. 130370, all inside the fourth donor data file,  *)
(*               so every window of this batch shares the width 250.       *)
(*               The translation keeps the pure-function check pointwise   *)
(*               (one comparison per n) and states every face over nat,    *)
(*               with the arithmetic run on binary N so each judgment      *)
(*               closes by computation.  The tables are extracted from the *)
(*               donor leaf FixedCheck.lean (positiveFixed line 6,         *)
(*               negativeFixed line 9); the 25 faces mirror                *)
(*               FactorialData04.lean lines 205 to 493 at windows          *)
(*               124120 .. 130370.                                         *)
(* Statements  : Set-carried identity type Id with constructor id_refl;    *)
(*               carriers posw, negw, wsum, uplift, possum, negsum,        *)
(*               point_ok, block_loop, check_fixed_block                   *)
(*               (nat -> nat -> bool); faces: the 25 vm_compute Examples   *)
(*               named exactly as the roster faceNames                     *)
(*               factorial_block_124120_124370_check through               *)
(*               factorial_block_130120_130370_check.  Each face is        *)
(*               Id (check_fixed_block start width) true, a Set statement; *)
(*               the vm_compute judgment carries the check and id_refl     *)
(*               discharges it.  No real-number library import, no         *)
(*               classical import, no assumption command of any kind,      *)
(*               no opaque placeholder anywhere.                           *)
(* Dependencies: Stdlib NArith only (constructive binary naturals).        *)
(*               Self-contained: no cast-module requires.                  *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> "" cwb_skirt_b20.v *)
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
   donor form (every window of this batch holds the width 250) *)
Definition check_fixed_block (lo : nat) (width : nat) : bool :=
  block_loop (N.of_nat lo) width.

(* ==================== the 25 batch-20 faces ==================== *)

(* donor b1-0501: FactorialData04.lean:205 *)
Example factorial_block_124120_124370_check :
    Id (check_fixed_block 124120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0502: FactorialData04.lean:217 *)
Example factorial_block_124370_124620_check :
    Id (check_fixed_block 124370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0503: FactorialData04.lean:229 *)
Example factorial_block_124620_124870_check :
    Id (check_fixed_block 124620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0504: FactorialData04.lean:241 *)
Example factorial_block_124870_125120_check :
    Id (check_fixed_block 124870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0505: FactorialData04.lean:253 *)
Example factorial_block_125120_125370_check :
    Id (check_fixed_block 125120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0506: FactorialData04.lean:265 *)
Example factorial_block_125370_125620_check :
    Id (check_fixed_block 125370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0507: FactorialData04.lean:277 *)
Example factorial_block_125620_125870_check :
    Id (check_fixed_block 125620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0508: FactorialData04.lean:289 *)
Example factorial_block_125870_126120_check :
    Id (check_fixed_block 125870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0509: FactorialData04.lean:301 *)
Example factorial_block_126120_126370_check :
    Id (check_fixed_block 126120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0510: FactorialData04.lean:313 *)
Example factorial_block_126370_126620_check :
    Id (check_fixed_block 126370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0511: FactorialData04.lean:325 *)
Example factorial_block_126620_126870_check :
    Id (check_fixed_block 126620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0512: FactorialData04.lean:337 *)
Example factorial_block_126870_127120_check :
    Id (check_fixed_block 126870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0513: FactorialData04.lean:349 *)
Example factorial_block_127120_127370_check :
    Id (check_fixed_block 127120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0514: FactorialData04.lean:361 *)
Example factorial_block_127370_127620_check :
    Id (check_fixed_block 127370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0515: FactorialData04.lean:373 *)
Example factorial_block_127620_127870_check :
    Id (check_fixed_block 127620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0516: FactorialData04.lean:385 *)
Example factorial_block_127870_128120_check :
    Id (check_fixed_block 127870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0517: FactorialData04.lean:397 *)
Example factorial_block_128120_128370_check :
    Id (check_fixed_block 128120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0518: FactorialData04.lean:409 *)
Example factorial_block_128370_128620_check :
    Id (check_fixed_block 128370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0519: FactorialData04.lean:421 *)
Example factorial_block_128620_128870_check :
    Id (check_fixed_block 128620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0520: FactorialData04.lean:433 *)
Example factorial_block_128870_129120_check :
    Id (check_fixed_block 128870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0521: FactorialData04.lean:445 *)
Example factorial_block_129120_129370_check :
    Id (check_fixed_block 129120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0522: FactorialData04.lean:457 *)
Example factorial_block_129370_129620_check :
    Id (check_fixed_block 129370%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0523: FactorialData04.lean:469 *)
Example factorial_block_129620_129870_check :
    Id (check_fixed_block 129620%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0524: FactorialData04.lean:481 *)
Example factorial_block_129870_130120_check :
    Id (check_fixed_block 129870%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.

(* donor b1-0525: FactorialData04.lean:493 *)
Example factorial_block_130120_130370_check :
    Id (check_fixed_block 130120%nat 250%nat) true.
Proof. vm_compute. exact id_refl. Qed.
