(* ======================================================================= *)
(* File        : cwb_rs_balanced.v                                         *)
(* Mission     : faces factorial_weights_divisors,                         *)
(*               factorial_weights_bounds, factorial_floor_balance,        *)
(*               factorial_weight_sum_nonpos, floorNumerator_mod_period,   *)
(*               floorBlock_join, checkFixedBlock_sound,                   *)
(*               factorial_certificate_00, factorial_certificate_05,       *)
(*               factorial_certificate_11 and factorial_join_0_360360      *)
(*               of the donor Rosser Schoenfeld module (Constants.lean     *)
(*               lines 276, 279, 282 and 285, Period.lean lines 51 and     *)
(*               95, FixedCheck.lean line 65, FactorialData00.lean,        *)
(*               FactorialData05.lean and FactorialData11.lean line 2060,  *)
(*               FactorialData.lean lines 28 to 80, namespace              *)
(*               RS12Factorial),                                           *)
(*               cast on the pure constructive surface of the zero-axiom   *)
(*               standard.                                                 *)
(*               Donor statements.  The first reads: every entry dw of     *)
(*               the table factorialWeights has its first component dw.1   *)
(*               as a divisor of the period 360360.  The second reads:     *)
(*               every entry dw of the table has the index dw.1 above      *)
(*               zero and at most 360360.  The third reads: the floor      *)
(*               numerator floorNumerator factorialWeights 360360 of the   *)
(*               table at the period end is zero.  The fourth reads: the   *)
(*               weight sum of the table is at most zero.  The fifth       *)
(*               reads: let P be above zero, let every index of a table    *)
(*               cs divide P, and let floorNumerator cs P be zero; then    *)
(*               floorNumerator cs n equals floorNumerator cs (n mod P)    *)
(*               for every n.  The sixth reads: a table carries the        *)
(*               block certificate on an interval when its floor           *)
(*               numerator is at least the block lower bound there; the    *)
(*               block lower bound is the certificate scale from 1 to 59,  *)
(*               and zero elsewhere.  If a table carries the block         *)
(*               certificate on the interval from lo to mid and on the     *)
(*               interval from mid to hi, then it carries the block        *)
(*               certificate on the interval from lo to hi.                *)
(*               The seventh reads: for the certificate table, if the      *)
(*               block checker accepts count points from a start, then     *)
(*               every point of the interval from the start carries the    *)
(*               block lower bound under its floor numerator.              *)
(*               The eighth reads: the certificate table carries the block *)
(*               certificate on the interval from 0 to 30030.  The ninth   *)
(*               reads the same on the interval from 150150 to 180180.     *)
(*               The tenth reads the same on the interval from 330330 to   *)
(*               360360.  The eleventh reads the same on the whole period, *)
(*               from 0 to 360360.                                         *)
(*               The first four donor proofs are the decision procedure    *)
(*               decide +kernel: a kernel computation over the fixed       *)
(*               table.  The cast keeps that structure: each quantifier    *)
(*               over the table is read entry by entry, and each decision  *)
(*               is a kernel computation over the table.  The fifth donor  *)
(*               proof is an induction, and the cast keeps its three       *)
(*               steps.  The sixth donor proof is a case analysis on the   *)
(*               comparison of the point with the midpoint, and the cast   *)
(*               keeps it.  The seventh donor proof is an induction on the *)
(*               count of the block, with the start generalized, and the   *)
(*               cast keeps it.  The eighth, the ninth and the tenth donor *)
(*               proofs are a tree of kernel decisions of the block        *)
(*               checker, each one made a block certificate by the         *)
(*               soundness face, and composed by the join face; the cast   *)
(*               keeps them.  The eleventh donor proof is the join tree    *)
(*               over the twelve certificate shards of the period; the     *)
(*               three shards of the roster faces above are carried in,    *)
(*               and each of the nine further shards is one kernel         *)
(*               decision of the twin of the checker over its 30030        *)
(*               points.                                                   *)
(*               Statement form.  Every statement of this leaf is          *)
(*               carried by Set at every position: no Prop occurs in a     *)
(*               conclusion or in a premise.  The table factorialWeights   *)
(*               and the floor numerator floorNumerator are the already    *)
(*               gated carriers of the sandbox leaf cwb_rs_weighted        *)
(*               (roster faces b2-05 and b2-06); the table is a list of    *)
(*               pairs (m, w) of a natural index and a rational weight,    *)
(*               and the floor numerator is a rational.  The membership of *)
(*               an entry in the table is the Set-carried inductive        *)
(*               rsB_InT of this leaf, with a head step and a tail step.   *)
(*               Five carriers of the leaf cwb_rs_weighted carry the       *)
(*               atomic predicates, each inhabited exactly when its test   *)
(*               of the standard library returns true: rsTnatDvdT (fst     *)
(*               dw) 360360 for the divisibility of the period by the      *)
(*               index (remainder test), rsTnatLtT 0 (fst dw) for the      *)
(*               index above zero (strict order test), rsTnatLeT (fst dw)  *)
(*               360360 for the index at most the period (order test),     *)
(*               rsTQeqT' x 0 for the rational equality with zero          *)
(*               (rational equality test), and rsTQleT' x 0 for the        *)
(*               rational order at most zero (rational order test).        *)
(*               The conjunction of the second donor statement is the      *)
(*               product, which is carried by Set.  The weight sum of the  *)
(*               fourth donor statement is the fold rsB_weightSum of this  *)
(*               leaf over the rational weights of the table: the donor    *)
(*               weight sum adds the integer weights of an integer table,  *)
(*               the weight sum of the leaf cwb_rs_weighted is typed over  *)
(*               integer tables, and the table of this surface is          *)
(*               rational.  The roster face floorNumerator_mod_period      *)
(*               keeps the three hypotheses of its donor statement as      *)
(*               explicit parameters, carried by rsTnatLtT 0 P for the     *)
(*               period above zero, by the entrywise certificate           *)
(*               rsB_allDvdT P cs, and by rsTQeqT' (floorNumerator cs P) 0 *)
(*               for the balance at the period end.  The closed instance   *)
(*               factorial_floorNumerator_mod_period discharges the        *)
(*               parameters at the certificate table by the roster faces   *)
(*               b2-13 and b2-15.  The block lower bound and the block     *)
(*               certificate of the sixth roster face are the carriers     *)
(*               rsB_blockLower and rsB_blockCert of this leaf.  The       *)
(*               lower bound is the certificate scale weightScale of the   *)
(*               leaf cwb_rs_weighted on the block from 1 to 59, and zero  *)
(*               elsewhere.  The certificate is the order of the lower     *)
(*               bound under the floor numerator on a half-open interval,  *)
(*               the point in the interval through the Set-carried orders. *)
(*               The block checker rsB_checkFixedBlock of the seventh      *)
(*               face is the donor checker checkFixedBlock on the          *)
(*               rational surface: the empty block is accepted, and a      *)
(*               block of one more point is accepted when the point test   *)
(*               holds at the start and the rest is accepted from the      *)
(*               next point.  The point test compares the negative part    *)
(*               of the floor numerator of the certificate table plus      *)
(*               the block lower bound with its positive part, by the      *)
(*               rational test; the parts are the folds rsB_negParts and   *)
(*               rsB_posParts over the table with the part carriers        *)
(*               rsB_posPart and rsB_negPart.  The acceptance is the       *)
(*               type Id on booleans.  The eighth and the ninth roster     *)
(*               faces are the block certificate of the certificate table  *)
(*               on the interval from 0 to 30030 and on the interval       *)
(*               from 150150 to 180180.                                    *)
(*               The first two roster faces are the pointwise form of      *)
(*               their donor quantifier over the entries of the table;     *)
(*               the third and the fourth are the direct form of their     *)
(*               statement.  No Prop-level twin of a donor statement is    *)
(*               declared in this leaf.                                    *)
(*               Proof.  The first two roster faces rest on an entrywise   *)
(*               certificate over the table, the product over the table    *)
(*               entries of the carrier of the entry.  The certificate     *)
(*               factorialWeights_allDivisors is carried by the fold       *)
(*               rsB_allDvdT.  The certificate of the bounds carrier,      *)
(*               factorialWeights_allBounds, is carried by the entrywise   *)
(*               product rsB_allT of the bounds carrier rsB_boundsT.       *)
(*               Each certificate is proved by the kernel computation of   *)
(*               the donor decision procedure: the machine evaluator       *)
(*               reduces the product over the fixed table to a product     *)
(*               of units, and the inhabitant is assembled from the        *)
(*               unit.  The extraction lemmas rsB_allDvdT_member and       *)
(*               rsB_allT_member pass from an entrywise certificate of a   *)
(*               list to any one member of the list by induction on the    *)
(*               membership proof.  Applied to the certificate table,      *)
(*               they give the two roster faces.  The third and the        *)
(*               fourth roster faces are proved by the same kernel         *)
(*               computation directly: the machine evaluator reduces the   *)
(*               equality test, or the order test, to the truth value, and *)
(*               the inhabitant of the identity type is the reflexive      *)
(*               step.  The weight sum itself is pinned as an exact        *)
(*               rational by the same computation.                         *)
(*               The fifth roster face keeps the three steps of its donor  *)
(*               proof.  The translation lemma                             *)
(*               rsB_floorNumerator_add_period passes, by induction on the *)
(*               table, from a divisible period to the floor numerator of  *)
(*               n + P as the sum of the floor numerators of n and of P;   *)
(*               its entry step rewrites the quotient (n + P) / m by the   *)
(*               division lemmas of the standard library and closes the    *)
(*               entry identity on the rationals by the ring tactic.       *)
(*               The iteration lemma rsB_floorNumerator_shift passes, by   *)
(*               induction on the multiplier q, to the invariance of the   *)
(*               floor numerator under m + q * P.  The roster face         *)
(*               decomposes n as n mod P + (n / P) * P and applies the     *)
(*               iteration lemma.  The proof scripts of these three faces  *)
(*               use the lemmas of the standard library on nat and on the  *)
(*               rationals through proof-internal equations, which the     *)
(*               casting rules permit for a statement carried by Set.      *)
(*               The sixth roster face keeps the case analysis of its      *)
(*               donor proof.  The split of the Set-carried goal is made   *)
(*               on the strict order test Nat.ltb n mid, since a           *)
(*               disjunction lives in Prop and is eliminated only          *)
(*               inside a subproof of Prop.  The point below the           *)
(*               midpoint, the test true, is the left parameter, through   *)
(*               rsTnatLtT_of_lt.  In the other case the order of the      *)
(*               midpoint under the point follows from Nat.le_gt_cases     *)
(*               and the falsity of the test, through rsTnatLeT_of_le.     *)
(*               The seventh roster face keeps the induction of its donor  *)
(*               proof, on the count with the start generalized.  The      *)
(*               empty block is refuted by the two order hypotheses.  In a *)
(*               block of one more point, the acceptance gives the point   *)
(*               test at the start and the acceptance of the rest, and the *)
(*               split of the Set-carried goal is made on the boolean      *)
(*               equality test of the point with the start.  At the start  *)
(*               itself, the face rsB_floorNumerator_parts, the donor      *)
(*               parts_floor_eq and fixed_floor_eq, rewrites the floor     *)
(*               numerator as its positive part minus its negative part,   *)
(*               and the point test gives the bound.  Above the start, the *)
(*               induction hypothesis applies at the successor start.      *)
(*               The arithmetic of these steps is made by the tactics lia  *)
(*               and lra of the standard library inside subgoals of Prop;  *)
(*               the two imports enter at this face, past the gated        *)
(*               faces above, whose import set stays unchanged.            *)
(*               The eighth, the ninth and the tenth roster faces keep the *)
(*               tree of their donor proofs, in the names and the order of *)
(*               the donor files: in each shard, 121 block certificates,   *)
(*               120 blocks of 250 points and one block of 30 points, tile *)
(*               the interval (from 0 to 30030, from 150150 to 180180, and *)
(*               from 330330 to 360360); 119 joins compose them, and the   *)
(*               roster face is the last join.  The eleventh roster face   *)
(*               is the root of the donor join tree over the twelve        *)
(*               certificate shards of the period (FactorialData.lean,     *)
(*               lines 28 to 80): the nine shards that the three roster    *)
(*               shards leave out are one kernel decision each over their  *)
(*               30030 points, and the eleven joins compose the twelve     *)
(*               shards along the donor tree.                              *)
(*               Each block certificate is the soundness face at a kernel  *)
(*               decision of the block checker on the block.  The checker  *)
(*               itself is not evaluated: it divides in the unary natural  *)
(*               numbers and converts every weight to a unary number at    *)
(*               every point, which lies far outside the time of a compile *)
(*               on thousands of points.  The support faces of this leaf   *)
(*               build the twin rsB_checkFixedBlockZ of the checker and    *)
(*               prove that the twin is the checker.  The twin is the same *)
(*               recursion as the checker, on the binary table rsB_tableZ  *)
(*               of indices, with the folds rsB_posPartsZ and              *)
(*               rsB_negPartsZ and the parts rsB_posPartZ and rsB_negPartZ *)
(*               of constant cost, one binary quotient per entry and       *)
(*               point; its bridges are rsB_posPartZ_bridge,               *)
(*               rsB_negPartZ_bridge, rsB_posPartsZ_bridge and             *)
(*               rsB_negPartsZ_bridge, specialized at the certificate      *)
(*               table by rsB_posPartsZ_fw and rsB_negPartsZ_fw.  With     *)
(*               this form, the 121 kernel decisions of one shard took     *)
(*               the gate about 218 seconds.  The bridge                   *)
(*               rsB_checkFixedBlockZ_bridge proves the twin equal to the  *)
(*               checker by the induction on the count with the start      *)
(*               generalized.  Each block is then a kernel decision of the *)
(*               twin through rsB_blockCert_of_checkZ.  The twin is a      *)
(*               self-contained sandbox support module inside this leaf;   *)
(*               no upstream face is consumed.                             *)
(*               No Coq.Reals import and no classical import anywhere;     *)
(*               no Axiom or Parameter declaration and no top-level        *)
(*               hypothesis; every face is closed at birth.                *)
(* Statements  : Set-carried membership rsB_InT with the constructors      *)
(*               rsB_InT_head and rsB_InT_tail (Inductive); entrywise      *)
(*               fold rsB_allDvdT (Fixpoint); entrywise certificate        *)
(*               factorialWeights_allDivisors (Theorem); extraction lemma  *)
(*               rsB_allDvdT_member (Lemma); roster face                   *)
(*               factorial_weights_divisors (Theorem, donor                *)
(*               Constants.lean line 276); entrywise product rsB_allT      *)
(*               (Fixpoint); extraction lemma rsB_allT_member (Lemma);     *)
(*               bounds carrier rsB_boundsT (Definition); entrywise        *)
(*               certificate factorialWeights_allBounds (Theorem);         *)
(*               roster face factorial_weights_bounds (Theorem, donor      *)
(*               Constants.lean line 279); roster face                     *)
(*               factorial_floor_balance (Theorem, donor Constants.lean    *)
(*               line 282); weight sum rsB_weightSum (Fixpoint); pinned    *)
(*               value factorialWeights_weightSum_value (Theorem); roster  *)
(*               face factorial_weight_sum_nonpos (Theorem, donor          *)
(*               Constants.lean line 285); period positivity               *)
(*               rsB_period_pos (Theorem); translation lemma               *)
(*               rsB_floorNumerator_add_period (Lemma; the private         *)
(*               auxiliary floorNumerator_add_period of the donor,         *)
(*               Period.lean line 31); iteration lemma                     *)
(*               rsB_floorNumerator_shift (Lemma; the induction on the     *)
(*               multiplier q of the donor proof); roster face             *)
(*               floorNumerator_mod_period (Theorem, donor Period.lean     *)
(*               line 51); closed instance                                 *)
(*               factorial_floorNumerator_mod_period (Theorem);            *)
(*               block lower bound rsB_blockLower (Definition); block      *)
(*               certificate rsB_blockCert (Definition); roster face       *)
(*               floorBlock_join (Theorem, donor Period.lean line 95);     *)
(*               part carriers rsB_posPart and rsB_negPart (Definitions);  *)
(*               entry term identity rsB_term_parts (Lemma); part folds    *)
(*               rsB_posParts and rsB_negParts (Fixpoints); parts lemma    *)
(*               rsB_floorNumerator_parts (Lemma); block checker           *)
(*               rsB_checkFixedBlock (Fixpoint); passage                   *)
(*               rsB_idT_of_eq_true (Lemma); roster face                   *)
(*               checkFixedBlock_sound (Theorem, donor                     *)
(*               FixedCheck.lean line 65); support faces of the fast twin: *)
(*               passage rsB_idT_of_eq, rsB_blockCert_of_check, table      *)
(*               rsB_tableZ (Fixpoint),                                    *)
(*               rsB_factorialWeightsZ (Definition), parts rsB_posPartZ    *)
(*               and rsB_negPartZ (Definitions), bridges                   *)
(*               rsB_posPartZ_bridge, rsB_negPartZ_bridge, folds           *)
(*               rsB_posPartsZ and rsB_negPartsZ (Fixpoints), bridges      *)
(*               rsB_posPartsZ_bridge, rsB_negPartsZ_bridge,               *)
(*               rsB_posPartsZ_fw, rsB_negPartsZ_fw, twin                  *)
(*               rsB_checkFixedBlockZ (Fixpoint), bridge                   *)
(*               rsB_checkFixedBlockZ_bridge, passage                      *)
(*               rsB_blockCert_of_checkZ (all Lemmas);                     *)
(*               Per shard: the 121 block certificates                     *)
(*               factorial_block_a_b and the 119 joins                     *)
(*               factorial_join_a_c of the donor shard, in the order of    *)
(*               the donor file (Lemmas); roster faces                     *)
(*               factorial_certificate_00, factorial_certificate_05 and    *)
(*               factorial_certificate_11 (Theorems, donor                 *)
(*               FactorialData00.lean, FactorialData05.lean and            *)
(*               FactorialData11.lean line 2060); the nine further shard   *)
(*               certificates factorial_certificate_01, _02, _03, _04,     *)
(*               _06, _07, _08, _09 and _10 (Lemmas, one kernel decision   *)
(*               per 30030-point shard) and the ten period joins           *)
(*               factorial_join_a_c with the roster face                   *)
(*               factorial_join_0_360360 (Theorem, donor FactorialData.lean *)
(*               lines 28 to 80).                                          *)
(* Dependencies: Stdlib only: QArith.QArith (the rational                  *)
(*               carrier Q of the table, the floor numerator, the weight   *)
(*               sum, the block lower bound, the rational order test and   *)
(*               its equivalence, the boolean conjunction lemma, the       *)
(*               equality and order carriers, the transitivity of the      *)
(*               rational equality, the integer injection inject_Z and its *)
(*               addition lemma, the ring tactic) and PeanoNat (the lemmas *)
(*               on nat); the arithmetic tactics lia and lra of the        *)
(*               modules Lia and Lqa, imported after the gated faces       *)
(*               above, at the roster face checkFixedBlock_sound; the      *)
(*               module ZArith (the binary integers, the conversions       *)
(*               Nat2Z, the comparison tests, and the division and         *)
(*               distribution lemmas of the integers), imported at the     *)
(*               support faces of the twin; the already gated sandbox      *)
(*               leaf cwb_rs_weighted of the same directory, for the table *)
(*               factorialWeights, the floor numerator floorNumerator, the *)
(*               certificate scale weightScale, the Set-carried identity   *)
(*               Id, the Set-carried carriers rsTnatDvdT, rsTnatLtT,       *)
(*               rsTnatLeT, rsTQeqT', rsTQleT' and rsTZeqT, the natural    *)
(*               embedding rsT_QofN, and the passages rsT_id_eq_true,      *)
(*               rsT_qeqT_of, rsT_qleT_of, rsT_zidT_of, rsTnatLeT_of_le    *)
(*               and rsTnatLtT_of_lt.  These names belong to               *)
(*               cwb_rs_weighted; a consumer imports that leaf directly.   *)
(*               No main-tree face is consumed.                            *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> "" cwb_rs_balanced.v *)
(*               after cwb_rs_weighted.v of the same directory.            *)
(* ======================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import PeanoNat.

(* The certificate table factorialWeights, the floor numerator
   floorNumerator, the Set-carried identity type Id and the
   Set-carried carriers of the orders and of the equality come from
   the gated leaf cwb_rs_weighted of the same directory; the header
   names them all. *)
Require Import cwb_rs_weighted.

(* ==================== Set-carried membership ==================== *)

(* Membership of an entry in a list, carried by Set.  The head step
   places an entry at the head of the list; the tail step keeps a
   member of the rest of the list a member of the whole list. *)
Inductive rsB_InT {A : Set} : A -> list A -> Set :=
| rsB_InT_head : forall (x : A) (l : list A), rsB_InT x (x :: l)
| rsB_InT_tail : forall (x y : A) (l : list A), rsB_InT x l -> rsB_InT x (y :: l).

(* ==================== the entrywise certificate ==================== *)

(* The entrywise certificate of a table cs at the period P: the
   product over the entries dw of the divisibility carriers of the
   index fst dw into P.  The list constructors are written by name,
   nil and cons: the list scope is not opened in this leaf, so the
   cons notation is not available in the pattern of the match. *)
Fixpoint rsB_allDvdT (P : nat) (cs : list (nat * Q)) : Set :=
  match cs with
  | nil => unit
  | cons dw cs' => prod (rsTnatDvdT (fst dw) P) (rsB_allDvdT P cs')
  end.

(* The entrywise certificate of the certificate table at the period
   360360: the kernel computation of the donor decision procedure.  The
   product over the fixed table reduces to a product of units, one unit
   per entry, and the inhabitant is assembled from the unit. *)
Theorem factorialWeights_allDivisors :
  rsB_allDvdT 360360%nat factorialWeights.
Proof. vm_compute. repeat constructor. Qed.

(* Extraction: a member of a table that carries the entrywise
   certificate has its own divisibility carrier.  The proof is the
   induction on the membership proof. *)
Lemma rsB_allDvdT_member :
  forall (P : nat) (cs : list (nat * Q)) (dw : nat * Q),
    rsB_InT dw cs -> rsB_allDvdT P cs -> rsTnatDvdT (fst dw) P.
Proof.
  intros P cs dw H.
  induction H as [x l | x y l Hm IH]; simpl; intro Hall;
    destruct Hall as [H1 H2].
  - exact H1.
  - exact (IH H2).
Qed.

(* ==================== the roster face ==================== *)

(* Donor face (RosserSchoenfeld/RS12/Constants.lean, line 276, namespace
   RS12Factorial): every entry dw of factorialWeights has the index
   dw.1 as a divisor of 360360.  On this surface the membership is the
   Set-carried rsB_InT and the divisibility is the Set-carried
   rsTnatDvdT; the statement is the pointwise form of the donor
   quantifier over the entries of the table. *)
Theorem factorial_weights_divisors :
  forall dw : nat * Q,
    rsB_InT dw factorialWeights -> rsTnatDvdT (fst dw) 360360%nat.
Proof.
  intros dw H.
  exact (rsB_allDvdT_member 360360%nat factorialWeights dw H
           factorialWeights_allDivisors).
Qed.

(* ============ the entrywise product of a predicate ============ *)

(* The entrywise product of a Set-carried predicate p over a list cs:
   the product over the entries a of the carriers p a.  The list
   constructors are written by name, as in rsB_allDvdT. *)
Fixpoint rsB_allT (A : Set) (p : A -> Set) (cs : list A) : Set :=
  match cs with
  | nil => unit
  | cons a cs' => prod (p a) (rsB_allT A p cs')
  end.

(* Extraction: a member of a list that carries the entrywise product
   of p has its own carrier p a.  The proof is the induction on the
   membership proof. *)
Lemma rsB_allT_member :
  forall (A : Set) (p : A -> Set) (cs : list A) (a : A),
    rsB_InT a cs -> rsB_allT A p cs -> p a.
Proof.
  intros A p cs a H.
  induction H as [x l | x y l Hm IH]; simpl; intro Hall;
    destruct Hall as [H1 H2].
  - exact H1.
  - exact (IH H2).
Qed.

(* ============ the roster face factorial_weights_bounds ============ *)

(* The bounds carrier of an entry: the index is above zero, and the
   index is at most the period. *)
Definition rsB_boundsT (dw : nat * Q) : Set :=
  prod (rsTnatLtT 0%nat (fst dw)) (rsTnatLeT (fst dw) 360360%nat).

(* The entrywise certificate of the bounds carrier over the
   certificate table: the kernel computation of the donor decision
   procedure.  The product over the fixed table reduces to a product
   of products of units, and the inhabitant is assembled from the
   unit. *)
Theorem factorialWeights_allBounds :
  rsB_allT (nat * Q) rsB_boundsT factorialWeights.
Proof. vm_compute. repeat constructor. Qed.

(* Donor face (RosserSchoenfeld/RS12/Constants.lean, line 279, namespace
   RS12Factorial): every entry dw of factorialWeights has the index
   dw.1 above zero and at most 360360.  On this surface the membership
   is the Set-carried rsB_InT, the two orders are the Set-carried
   rsTnatLtT and rsTnatLeT, and the conjunction is the Set-carried
   product; the statement is the pointwise form of the donor
   quantifier over the entries of the table. *)
Theorem factorial_weights_bounds :
  forall dw : nat * Q,
    rsB_InT dw factorialWeights ->
    prod (rsTnatLtT 0%nat (fst dw)) (rsTnatLeT (fst dw) 360360%nat).
Proof.
  intros dw H.
  exact (rsB_allT_member (nat * Q) rsB_boundsT factorialWeights dw H
           factorialWeights_allBounds).
Qed.

(* ============ the roster face factorial_floor_balance ============ *)

(* Donor face (RosserSchoenfeld/RS12/Constants.lean, line 282, namespace
   RS12Factorial): the floor numerator of the certificate table at the
   period end is zero, the boundary condition of the certificate.  The
   table factorialWeights and the carrier floorNumerator come from the
   sandbox leaf cwb_rs_weighted (roster faces b2-05 and b2-06); the
   floor numerator is a rational, and the equality with zero is the
   Set-carried rational equality rsTQeqT' of the same leaf.  The proof
   is the kernel computation of the donor decision procedure: the
   machine evaluator reduces the equality test to the truth value, and
   the inhabitant of the identity type is the reflexive step. *)
Theorem factorial_floor_balance :
  rsTQeqT' (floorNumerator factorialWeights 360360%nat) 0%Q.
Proof. vm_compute. apply id_refl. Qed.

(* ============ the roster face factorial_weight_sum_nonpos ============ *)

(* The weight sum of a rational table: the running sum of the weights,
   from the empty sum zero.  It is the rational twin of the donor
   weight sum (RosserSchoenfeld/RS12/FactorialBound.lean, line 9, the
   sum of the integer weights of a table): the table of this surface
   carries the same weights as rationals. *)
Fixpoint rsB_weightSum (cs : list (nat * Q)) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' => (snd dw + rsB_weightSum cs')%Q
  end.

(* The value of the weight sum of the certificate table, pinned by the
   kernel computation. *)
Theorem factorialWeights_weightSum_value :
  rsTQeqT' (rsB_weightSum factorialWeights) (Qmake (-20569384)%Z 1%positive).
Proof. vm_compute. apply id_refl. Qed.

(* Donor face (RosserSchoenfeld/RS12/Constants.lean, line 285, namespace
   RS12Factorial): the weight sum of the certificate table is at most
   zero.  The table factorialWeights comes from the sandbox leaf
   cwb_rs_weighted (roster face b2-05); the order at most zero is the
   Set-carried rational order rsTQleT' of the same leaf.  The proof is
   the kernel computation of the donor decision procedure: the machine
   evaluator reduces the order test to the truth value, and the
   inhabitant of the identity type is the reflexive step. *)
Theorem factorial_weight_sum_nonpos :
  rsTQleT' (rsB_weightSum factorialWeights) 0%Q.
Proof. vm_compute. apply id_refl. Qed.

(* ============ the roster face floorNumerator_mod_period ============ *)

(* Period positivity of the certificate period, by the kernel
   computation. *)
Theorem rsB_period_pos : rsTnatLtT 0 360360%nat.
Proof. vm_compute. exact tt. Qed.

(* Translation step of the donor proof (Period.lean, lines 31 to 42, the
   private auxiliary floorNumerator_add_period): under a period above
   zero whose divisibility by every index of the table is certified,
   the floor numerator of n + P is the sum of the floor numerators of
   n and of P.  The proof is the induction on the table.  The entry
   step is carried on an equation of the rationals: the division
   lemmas of the standard library rewrite the quotient (n + P) / m,
   the additivity face rsTqN_add and the induction hypothesis enter by
   setoid rewriting, and the ring tactic closes the identity. *)
Lemma rsB_floorNumerator_add_period :
  forall (P : nat) (cs : list (nat * Q)),
    rsTnatLtT 0 P ->
    rsB_allDvdT P cs ->
    forall n : nat,
      rsTQeqT' (floorNumerator cs (n + P))
               ((floorNumerator cs n + floorNumerator cs P)%Q).
Proof.
  intros P cs HP.
  induction cs as [| dw cs IH]; intro Hd; intro n.
  - vm_compute. apply id_refl.
  - destruct dw as [m w].
    simpl in Hd.
    destruct Hd as [Hm Hcs].
    assert (Hm' : rsTnatDvdT m P). { exact Hm. }
    rewrite floorNumerator_cons, floorNumerator_cons, floorNumerator_cons.
    apply rsT_qeqT_of.
    assert (Hlt : (0 < P)%nat).
    { unfold rsTnatLtT in HP. destruct (Nat.ltb 0 P) eqn:E.
      - apply Nat.ltb_lt. exact E.
      - destruct HP. }
    assert (Hmod : Nat.modulo P m = 0).
    { unfold rsTnatDvdT in Hm'.
      destruct (Nat.eqb (Nat.modulo P m) 0) eqn:E.
      - apply Nat.eqb_eq. exact E.
      - destruct Hm'. }
    assert (Hm0 : m <> 0).
    { intro H0. rewrite H0, Nat.mod_0_r in Hmod.
      rewrite Hmod in Hlt. inversion Hlt. }
    assert (Hdecomp : P = m * (P / m)).
    { pose proof (Nat.div_mod P m Hm0) as Hdm.
      rewrite Hmod, Nat.add_0_r in Hdm. exact Hdm. }
    assert (Hdiveq : (n + P) / m = n / m + P / m).
    { transitivity ((n + m * (P / m)) / m).
      - rewrite <- Hdecomp. reflexivity.
      - rewrite Nat.mul_comm. apply Nat.div_add. exact Hm0. }
    rewrite Hdiveq.
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsTqN_add (n / m) (P / m)))).
    rewrite (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ (IH Hcs n))).
    ring.
Qed.

(* Iteration step of the donor proof (Period.lean, line 54, the
   inductive claim hp): under the translation step and the balance of
   the table at P, the floor numerator of m + q * P is the floor
   numerator of m, for every multiplier q.  The proof is the
   induction on the multiplier. *)
Lemma rsB_floorNumerator_shift :
  forall (P : nat) (cs : list (nat * Q)),
    (forall n : nat,
       rsTQeqT' (floorNumerator cs (n + P))
                ((floorNumerator cs n + floorNumerator cs P)%Q)) ->
    rsTQeqT' (floorNumerator cs P) 0%Q ->
    forall m q : nat,
      rsTQeqT' (floorNumerator cs (m + q * P)) (floorNumerator cs m).
Proof.
  intros P cs Hadd Hzero m q.
  assert (Hadd' : forall n : nat,
            Qeq (floorNumerator cs (n + P))
                 (Qplus (floorNumerator cs n) (floorNumerator cs P))).
  { intro n. exact (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ (Hadd n))). }
  assert (Hzero' : Qeq (floorNumerator cs P) 0%Q).
  { exact (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ Hzero)). }
  apply rsT_qeqT_of.
  induction q as [| q IHq].
  - rewrite Nat.mul_0_l, Nat.add_0_r. apply Qeq_refl.
  - rewrite Nat.mul_succ_l, Nat.add_assoc, Hadd', IHq, Hzero'. ring.
Qed.

(* Donor face (RosserSchoenfeld/RS12/Period.lean, line 51, namespace
   RS12Factorial): for a period P above zero, a table cs whose indices
   all divide P, and a vanishing floor numerator of cs at P, the floor
   numerator of cs at n equals the floor numerator of cs at n mod P,
   for every n.  On this surface the three hypotheses are the
   Set-carried parameters of the statement, and the equality is the
   Set-carried rational equality.  The proof is the donor proof: the
   iteration step, then the decomposition of n as its remainder and
   its quotient times the period. *)
Theorem floorNumerator_mod_period :
  forall (cs : list (nat * Q)) (P : nat),
    rsTnatLtT 0 P ->
    rsB_allDvdT P cs ->
    rsTQeqT' (floorNumerator cs P) 0%Q ->
    forall n : nat,
      rsTQeqT' (floorNumerator cs n) (floorNumerator cs (n mod P)).
Proof.
  intros cs P HP Hd Hb n.
  assert (Hlt : (0 < P)%nat).
  { unfold rsTnatLtT in HP. destruct (Nat.ltb 0 P) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - destruct HP. }
  assert (Hm0 : P <> 0).
  { intro H0. rewrite H0 in Hlt. inversion Hlt. }
  assert (Hn : n mod P + (n / P) * P = n).
  { pose proof (Nat.div_mod n P Hm0) as Hdm.
    rewrite Nat.mul_comm, Nat.add_comm in Hdm. symmetry. exact Hdm. }
  assert (Hshift : Qeq (floorNumerator cs (n mod P + (n / P) * P))
                         (floorNumerator cs (n mod P))).
  { exact (proj1 (Qeq_bool_iff _ _)
             (rsT_id_eq_true _
                (rsB_floorNumerator_shift P cs
                   (rsB_floorNumerator_add_period P cs HP Hd) Hb
                   (n mod P) (n / P)))). }
  apply rsT_qeqT_of.
  rewrite <- Hshift, Hn.
  apply Qeq_refl.
Qed.

(* The closed instance at the certificate table: the roster faces b2-13
   (factorial_weights_divisors, through its entrywise certificate) and
   b2-15 (factorial_floor_balance) discharge the parameters of the
   roster face at the period 360360. *)
Theorem factorial_floorNumerator_mod_period :
  forall n : nat,
    rsTQeqT' (floorNumerator factorialWeights n)
             (floorNumerator factorialWeights (n mod 360360%nat)).
Proof.
  intros n.
  exact (floorNumerator_mod_period factorialWeights 360360%nat
           rsB_period_pos factorialWeights_allDivisors
           factorial_floor_balance n).
Qed.

(* ============ the roster face floorBlock_join ============ *)

(* The lower bound of one block of the certificate: the certificate
   scale on the block from 1 to 59, and zero elsewhere.  The donor
   states the bound with the integer ten to the sixth; the table of
   this surface carries rationals, so the bound is the rational
   weightScale of the sandbox leaf cwb_rs_weighted. *)
Definition rsB_blockLower (n : nat) : Q :=
  if andb (Nat.ltb 0 n) (Nat.ltb n 60) then weightScale else 0%Q.

(* The block certificate of a table on the half-open interval from lo
   to hi: at every point of the interval, the floor numerator is at
   least the block lower bound. *)
Definition rsB_blockCert (cs : list (nat * Q)) (lo hi : nat) : Set :=
  forall n : nat,
    rsTnatLeT lo n -> rsTnatLtT n hi ->
    rsTQleT' (rsB_blockLower n) (floorNumerator cs n).

(* Donor face (RosserSchoenfeld/RS12/Period.lean, line 95, namespace
   RS12Factorial): a table with the block certificate on the interval
   from lo to mid and on the interval from mid to hi has the block
   certificate on the interval from lo to hi.  The proof is the donor
   proof: the case analysis on the comparison of the point with the
   midpoint, and each case is one of the two parameters.  The split of
   the Set-carried goal is made on the strict order test, a boolean;
   the disjunction Nat.le_gt_cases lives in Prop and is eliminated
   only inside the order subproof. *)
Theorem floorBlock_join :
  forall (cs : list (nat * Q)) (lo mid hi : nat),
    rsB_blockCert cs lo mid ->
    rsB_blockCert cs mid hi ->
    rsB_blockCert cs lo hi.
Proof.
  intros cs lo mid hi Hl Hr.
  unfold rsB_blockCert in Hl, Hr.
  unfold rsB_blockCert.
  intros n Hlo Hhi.
  destruct (Nat.ltb n mid) eqn:E.
  - apply Hl.
    + exact Hlo.
    + apply rsTnatLtT_of_lt. apply Nat.ltb_lt. exact E.
  - apply Hr.
    + apply rsTnatLeT_of_le.
      destruct (Nat.le_gt_cases mid n) as [Hge | Hgt].
      * exact Hge.
      * exfalso.
        assert (E' : Nat.ltb n mid = true).
        { apply (proj2 (Nat.ltb_lt n mid)). exact Hgt. }
        rewrite E in E'. discriminate E'.
    + exact Hhi.
Qed.

(* ============ the roster face checkFixedBlock_sound ============ *)

(* The two arithmetic tactics of the standard library, lia on the natural
   numbers and lra on the rationals, enter at this face.  The import is
   placed here, after the faces above, so that the import set in which
   those faces compile stays unchanged. *)
From Stdlib Require Import Lia Lqa.

(* The positive part of a weight: zero for a weight of non-positive
   numerator, the weight itself otherwise. *)
Definition rsB_posPart (w : Q) : Q :=
  if Nat.eqb (Z.to_nat (Qnum w)) 0 then 0%Q else w.

(* The negative part of a weight: the opposite of the weight for a
   weight of non-positive numerator, zero otherwise. *)
Definition rsB_negPart (w : Q) : Q :=
  if Nat.eqb (Z.to_nat (Qnum w)) 0 then Qopp w else 0%Q.

(* The term of one entry of the floor numerator: the weight times the
   rational carrying the quotient is the positive part of the weight
   times that rational, minus the negative part of the weight times
   that rational.  The proof is the case analysis on the sign test, and
   the ring tactic on each case. *)
Lemma rsB_term_parts : forall (w : Q) (k : nat),
    rsTQeqT' ((w * rsT_QofN k)%Q)
             ((rsB_posPart w * rsT_QofN k - rsB_negPart w * rsT_QofN k)%Q).
Proof.
  intros w k. apply rsT_qeqT_of.
  unfold rsB_posPart, rsB_negPart.
  destruct (Nat.eqb (Z.to_nat (Qnum w)) 0).
  - ring.
  - ring.
Qed.

(* The positive part of the floor numerator of a table at n: the sum of
   the positive parts of the weights times the quotient, over the table
   (donor positiveParts, FixedCheck.lean line 24). *)
Fixpoint rsB_posParts (cs : list (nat * Q)) (n : nat) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' =>
      (rsB_posPart (snd dw) * rsT_QofN (n / fst dw) + rsB_posParts cs' n)%Q
  end.

(* The negative part of the floor numerator of a table at n: the sum of
   the negative parts of the weights times the quotient, over the table
   (donor negativeParts, FixedCheck.lean line 29). *)
Fixpoint rsB_negParts (cs : list (nat * Q)) (n : nat) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' =>
      (rsB_negPart (snd dw) * rsT_QofN (n / fst dw) + rsB_negParts cs' n)%Q
  end.

(* The floor numerator of a table is its positive part minus its
   negative part (donor parts_floor_eq, FixedCheck.lean line 34, and
   fixed_floor_eq, line 58). *)
Lemma rsB_floorNumerator_parts : forall (cs : list (nat * Q)) (n : nat),
    rsTQeqT' (floorNumerator cs n)
             (Qminus (rsB_posParts cs n) (rsB_negParts cs n)).
Proof.
  intros cs n. apply rsT_qeqT_of.
  induction cs as [| dw cs IH].
  - rewrite floorNumerator_nil. cbn [rsB_posParts rsB_negParts]. ring.
  - destruct dw as [m w].
    rewrite floorNumerator_cons.
    cbn [rsB_posParts rsB_negParts fst snd].
    rewrite IH.
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_term_parts w (n / m)))).
    ring.
Qed.

(* The block checker (donor FixedCheck.lean, lines 11 to 16): the empty
   block is accepted; a block of one more point is accepted when the
   point test holds at the start and the rest is accepted from the next
   point.  The point test compares the negative part of the floor
   numerator of the certificate table plus the block lower bound with
   its positive part.  The donor compares natural numbers; on this
   surface the parts are rationals and the comparison is the rational
   order test. *)
Fixpoint rsB_checkFixedBlock (start count : nat) : bool :=
  match count with
  | 0 => true
  | S count' =>
      andb (Qle_bool
              ((rsB_negParts factorialWeights start
                + rsB_blockLower start)%Q)
              (rsB_posParts factorialWeights start))
           (rsB_checkFixedBlock (S start) count')
  end.

(* Passage from a boolean equation to the identity type. *)
Lemma rsB_idT_of_eq_true : forall b : bool, b = true -> Id b true.
Proof.
  intros b H. rewrite H. apply id_refl.
Qed.

(* Donor face (RosserSchoenfeld/RS12/FixedCheck.lean, line 65, namespace
   RS12Factorial): if the block checker accepts count points from start,
   then every point n of the interval from start to start + count
   carries the block lower bound under the floor numerator of the
   certificate table.  On this surface the acceptance is the identity
   type on booleans, the two orders are the Set-carried nat orders, and
   the bound is the Set-carried rational order.  The proof is the donor
   proof: the induction on the count with the start generalized.  The
   split of the Set-carried goal is made on the boolean equality test
   of the point with the start; the arithmetic steps are subgoals of
   Prop. *)
Theorem checkFixedBlock_sound :
  forall (start count : nat),
    Id (rsB_checkFixedBlock start count) true ->
    forall n : nat,
      rsTnatLeT start n ->
      rsTnatLtT n (start + count) ->
      rsTQleT' (rsB_blockLower n)
               (floorNumerator factorialWeights n).
Proof.
  intros start count. revert start.
  induction count as [| count IH]; intros start Hc n Hlo Hhi.
  - assert (Hf : False).
    { assert (Hle : (start <= n)%nat).
      { unfold rsTnatLeT in Hlo. destruct (Nat.leb start n) eqn:E.
        - apply Nat.leb_le. exact E.
        - destruct Hlo. }
      assert (Hlt : (n < start + 0)%nat).
      { unfold rsTnatLtT in Hhi. destruct (Nat.ltb n (start + 0)) eqn:E.
        - apply Nat.ltb_lt. exact E.
        - destruct Hhi. }
      lia. }
    destruct Hf.
  - assert (Hb : rsB_checkFixedBlock start (S count) = true).
    { apply rsT_id_eq_true. exact Hc. }
    cbn [rsB_checkFixedBlock] in Hb.
    apply andb_true_iff in Hb.
    assert (H1 : Qle_bool
                   ((rsB_negParts factorialWeights start
                     + rsB_blockLower start)%Q)
                   (rsB_posParts factorialWeights start) = true).
    { exact (proj1 Hb). }
    assert (H2 : rsB_checkFixedBlock (S start) count = true).
    { exact (proj2 Hb). }
    clear Hb.
    destruct (Nat.eqb n start) eqn:En.
    + assert (Hns : n = start). { apply Nat.eqb_eq. exact En. }
      rewrite Hns.
      apply rsT_qleT_of.
      rewrite (proj1 (Qeq_bool_iff _ _)
                 (rsT_id_eq_true _
                    (rsB_floorNumerator_parts factorialWeights start))).
      apply (proj2 (Qle_bool_iff _ _)).
      apply (proj1 (Qle_bool_iff _ _)) in H1.
      lra.
    + apply (IH (S start)).
      * apply rsB_idT_of_eq_true. exact H2.
      * assert (Hle : (start <= n)%nat).
        { unfold rsTnatLeT in Hlo. destruct (Nat.leb start n) eqn:E.
          - apply Nat.leb_le. exact E.
          - destruct Hlo. }
        assert (Hne : n <> start).
        { exact (proj1 (Nat.eqb_neq n start) En). }
        apply rsTnatLeT_of_le. lia.
      * assert (Hlt : (n < start + S count)%nat).
        { unfold rsTnatLtT in Hhi.
          destruct (Nat.ltb n (start + S count)) eqn:E.
          - apply Nat.ltb_lt. exact E.
          - destruct Hhi. }
        apply rsTnatLtT_of_lt. lia.
Qed.

(* ============ fast twin of the block checker (support faces) ============ *)

(* The block checker rsB_checkFixedBlock computes the quotient of its
   point by every index of the table in the unary natural numbers, and
   it reads the sign of a weight through a conversion of the numerator
   of the weight to a unary number.  A kernel decision of that checker
   on thousands of points lies far outside the time of a compile.  The
   faces of this section build a twin of the checker that computes the
   same point test with binary quotients and with a sign test of
   constant cost, and they prove that the twin is the checker, block by
   block.  The certificate leaves below are then kernel decisions of
   the twin.  The faces are a self-contained sandbox support module
   inside this leaf; no upstream face is consumed. *)

(* The conversion lemmas between the natural numbers and the binary
   integers enter at this point, after the gated faces above, like the
   import before it. *)
From Stdlib Require Import ZArith.


(* Passage from a boolean equation to the identity type. *)
Lemma rsB_idT_of_eq : forall (b1 b2 : bool), b1 = b2 -> Id b1 b2.
Proof.
  intros b1 b2 H. rewrite H. apply id_refl.
Qed.

(* A block accepted by the checker carries the block certificate: the
   soundness face of the checker at the block. *)
Lemma rsB_blockCert_of_check : forall (start count : nat),
    Id (rsB_checkFixedBlock start count) true ->
    rsB_blockCert factorialWeights start (start + count).
Proof.
  intros start count H. exact (checkFixedBlock_sound start count H).
Qed.

(* The table with binary indices: the index of each entry as a binary
   integer, the weight unchanged. *)
Fixpoint rsB_tableZ (cs : list (nat * Q)) : list (Z * Q) :=
  match cs with
  | nil => nil
  | cons dw cs' => cons (Z.of_nat (fst dw), snd dw) (rsB_tableZ cs')
  end.

Definition rsB_factorialWeightsZ : list (Z * Q) :=
  rsB_tableZ factorialWeights.

(* The positive part of a weight by a sign test of constant cost: the
   weight itself when its numerator is at least one, and zero otherwise.
   The test clips the numerator at one before the conversion, so the
   conversion meets at most a one. *)
Definition rsB_posPartZ (w : Q) : Q :=
  if Nat.eqb (Z.to_nat (Z.min (Qnum w) 1)) 1 then w else 0%Q.

(* The negative part of a weight by the same test: zero when the
   numerator is at least one, and the opposite of the weight otherwise. *)
Definition rsB_negPartZ (w : Q) : Q :=
  if Nat.eqb (Z.to_nat (Z.min (Qnum w) 1)) 1 then 0%Q else Qopp w.

(* The parts of constant cost are the parts. *)
Lemma rsB_posPartZ_bridge : forall w : Q,
    rsTQeqT' (rsB_posPart w) (rsB_posPartZ w).
Proof.
  intro w. apply rsT_qeqT_of.
  unfold rsB_posPart, rsB_posPartZ.
  destruct (Nat.eqb (Z.to_nat (Qnum w)) 0) eqn:E1;
    destruct (Nat.eqb (Z.to_nat (Z.min (Qnum w) 1)) 1) eqn:E2.
  - exfalso. apply Nat.eqb_eq in E1. apply Nat.eqb_eq in E2. lia.
  - reflexivity.
  - reflexivity.
  - exfalso. apply Nat.eqb_neq in E1. apply Nat.eqb_neq in E2. lia.
Qed.

Lemma rsB_negPartZ_bridge : forall w : Q,
    rsTQeqT' (rsB_negPart w) (rsB_negPartZ w).
Proof.
  intro w. apply rsT_qeqT_of.
  unfold rsB_negPart, rsB_negPartZ.
  destruct (Nat.eqb (Z.to_nat (Qnum w)) 0) eqn:E1;
    destruct (Nat.eqb (Z.to_nat (Z.min (Qnum w) 1)) 1) eqn:E2.
  - exfalso. apply Nat.eqb_eq in E1. apply Nat.eqb_eq in E2. lia.
  - reflexivity.
  - reflexivity.
  - exfalso. apply Nat.eqb_neq in E1. apply Nat.eqb_neq in E2. lia.
Qed.

(* The parts of the floor numerator of a table with binary indices at a
   binary point s: the folds of rsB_posParts and rsB_negParts, with the
   binary quotient of s by the index and the parts of constant cost. *)
Fixpoint rsB_posPartsZ (cs : list (Z * Q)) (s : Z) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' =>
      (rsB_posPartZ (snd dw) * Qmake ((s / fst dw)%Z) 1%positive
       + rsB_posPartsZ cs' s)%Q
  end.

Fixpoint rsB_negPartsZ (cs : list (Z * Q)) (s : Z) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' =>
      (rsB_negPartZ (snd dw) * Qmake ((s / fst dw)%Z) 1%positive
       + rsB_negPartsZ cs' s)%Q
  end.

(* The parts with binary quotients are the parts: at the binary image of
   a point, the binary quotient of the image by the image of an index is
   the image of the nat quotient. *)
Lemma rsB_posPartsZ_bridge : forall (cs : list (nat * Q)) (n : nat),
    rsTQeqT' (rsB_posParts cs n)
             (rsB_posPartsZ (rsB_tableZ cs) (Z.of_nat n)).
Proof.
  intros cs n. apply rsT_qeqT_of.
  induction cs as [| dw cs IH].
  - reflexivity.
  - destruct dw as [d w].
    cbn [rsB_tableZ rsB_posParts rsB_posPartsZ fst snd].
    rewrite IH.
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_posPartZ_bridge w))).
    unfold rsT_QofN.
    rewrite Nat2Z.inj_div.
    reflexivity.
Qed.

Lemma rsB_negPartsZ_bridge : forall (cs : list (nat * Q)) (n : nat),
    rsTQeqT' (rsB_negParts cs n)
             (rsB_negPartsZ (rsB_tableZ cs) (Z.of_nat n)).
Proof.
  intros cs n. apply rsT_qeqT_of.
  induction cs as [| dw cs IH].
  - reflexivity.
  - destruct dw as [d w].
    cbn [rsB_tableZ rsB_negParts rsB_negPartsZ fst snd].
    rewrite IH.
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_negPartZ_bridge w))).
    unfold rsT_QofN.
    rewrite Nat2Z.inj_div.
    reflexivity.
Qed.

(* The two bridges at the certificate table. *)
Lemma rsB_posPartsZ_fw : forall n : nat,
    rsTQeqT' (rsB_posParts factorialWeights n)
             (rsB_posPartsZ rsB_factorialWeightsZ (Z.of_nat n)).
Proof.
  intro n. exact (rsB_posPartsZ_bridge factorialWeights n).
Qed.

Lemma rsB_negPartsZ_fw : forall n : nat,
    rsTQeqT' (rsB_negParts factorialWeights n)
             (rsB_negPartsZ rsB_factorialWeightsZ (Z.of_nat n)).
Proof.
  intro n. exact (rsB_negPartsZ_bridge factorialWeights n).
Qed.

(* The twin of the block checker: the same recursion as the checker, on
   the certificate table with binary indices, with one binary quotient
   per entry and point, the parts of constant cost, and the block lower
   bound at the unary point.  This is the form whose gate time was
   measured: the kernel decisions of one certificate shard took the gate
   about 218 seconds. *)
Fixpoint rsB_checkFixedBlockZ (cs : list (Z * Q)) (s : Z) (n count : nat) : bool :=
  match count with
  | 0 => true
  | S count' =>
      (Qle_bool (rsB_negPartsZ cs s + rsB_blockLower n)
                (rsB_posPartsZ cs s) &&
       rsB_checkFixedBlockZ cs (Z.succ s) (S n) count')%bool
  end.

(* The twin is the checker: at every point, the parts with binary
   quotients are the parts, by the two bridges at the certificate table;
   the recursion is the induction on the count, with the start
   generalized. *)
Lemma rsB_checkFixedBlockZ_bridge : forall (start count : nat),
    Id (rsB_checkFixedBlock start count)
       (rsB_checkFixedBlockZ rsB_factorialWeightsZ (Z.of_nat start)
                            start count).
Proof.
  intros start count. revert start.
  induction count as [| count' IH]; intro s.
  - cbn [rsB_checkFixedBlock rsB_checkFixedBlockZ]. apply id_refl.
  - apply rsB_idT_of_eq.
    cbn [rsB_checkFixedBlock rsB_checkFixedBlockZ].
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_negPartsZ_fw s))).
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_posPartsZ_fw s))).
    rewrite <- Nat2Z.inj_succ.
    destruct (IH (S s)).
    reflexivity.
Qed.

(* A block accepted by the twin carries the block certificate. *)
Lemma rsB_blockCert_of_checkZ : forall (start count : nat),
    rsB_checkFixedBlockZ rsB_factorialWeightsZ (Z.of_nat start) start count = true ->
    rsB_blockCert factorialWeights start (start + count).
Proof.
  intros start count H.
  apply rsB_blockCert_of_check.
  apply rsB_idT_of_eq_true.
  assert (Heq : rsB_checkFixedBlock start count
                = rsB_checkFixedBlockZ rsB_factorialWeightsZ
                      (Z.of_nat start) start count).
  { destruct (rsB_checkFixedBlockZ_bridge start count). reflexivity. }
  rewrite Heq. exact H.
Qed.

(* The certificate shard of the donor (FactorialData00.lean, lines 13 to
   2062): the interval from 0 to 30030 is tiled by 121 blocks, 120 of
   250 points and one of 30 points; 119 joins compose them, and the
   roster face is the last join.  Each block certificate is the
   soundness face of the checker at a kernel decision of the twin of
   the checker on the block; in the donor, factorial_block_a_b_check
   is the decision and factorial_block_a_b follows from it by
   checkFixedBlock_sound.  The names and the order are those of the
   donor file. *)
Lemma factorial_block_0_250 : rsB_blockCert factorialWeights 0 250.
Proof. exact (rsB_blockCert_of_checkZ 0 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_250_500 : rsB_blockCert factorialWeights 250 500.
Proof. exact (rsB_blockCert_of_checkZ 250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_500_750 : rsB_blockCert factorialWeights 500 750.
Proof. exact (rsB_blockCert_of_checkZ 500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_750_1000 : rsB_blockCert factorialWeights 750 1000.
Proof. exact (rsB_blockCert_of_checkZ 750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_1000_1250 : rsB_blockCert factorialWeights 1000 1250.
Proof. exact (rsB_blockCert_of_checkZ 1000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_1250_1500 : rsB_blockCert factorialWeights 1250 1500.
Proof. exact (rsB_blockCert_of_checkZ 1250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_1500_1750 : rsB_blockCert factorialWeights 1500 1750.
Proof. exact (rsB_blockCert_of_checkZ 1500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_1750_2000 : rsB_blockCert factorialWeights 1750 2000.
Proof. exact (rsB_blockCert_of_checkZ 1750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_2000_2250 : rsB_blockCert factorialWeights 2000 2250.
Proof. exact (rsB_blockCert_of_checkZ 2000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_2250_2500 : rsB_blockCert factorialWeights 2250 2500.
Proof. exact (rsB_blockCert_of_checkZ 2250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_2500_2750 : rsB_blockCert factorialWeights 2500 2750.
Proof. exact (rsB_blockCert_of_checkZ 2500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_2750_3000 : rsB_blockCert factorialWeights 2750 3000.
Proof. exact (rsB_blockCert_of_checkZ 2750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_3000_3250 : rsB_blockCert factorialWeights 3000 3250.
Proof. exact (rsB_blockCert_of_checkZ 3000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_3250_3500 : rsB_blockCert factorialWeights 3250 3500.
Proof. exact (rsB_blockCert_of_checkZ 3250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_3500_3750 : rsB_blockCert factorialWeights 3500 3750.
Proof. exact (rsB_blockCert_of_checkZ 3500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_3750_4000 : rsB_blockCert factorialWeights 3750 4000.
Proof. exact (rsB_blockCert_of_checkZ 3750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_4000_4250 : rsB_blockCert factorialWeights 4000 4250.
Proof. exact (rsB_blockCert_of_checkZ 4000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_4250_4500 : rsB_blockCert factorialWeights 4250 4500.
Proof. exact (rsB_blockCert_of_checkZ 4250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_4500_4750 : rsB_blockCert factorialWeights 4500 4750.
Proof. exact (rsB_blockCert_of_checkZ 4500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_4750_5000 : rsB_blockCert factorialWeights 4750 5000.
Proof. exact (rsB_blockCert_of_checkZ 4750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_5000_5250 : rsB_blockCert factorialWeights 5000 5250.
Proof. exact (rsB_blockCert_of_checkZ 5000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_5250_5500 : rsB_blockCert factorialWeights 5250 5500.
Proof. exact (rsB_blockCert_of_checkZ 5250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_5500_5750 : rsB_blockCert factorialWeights 5500 5750.
Proof. exact (rsB_blockCert_of_checkZ 5500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_5750_6000 : rsB_blockCert factorialWeights 5750 6000.
Proof. exact (rsB_blockCert_of_checkZ 5750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_6000_6250 : rsB_blockCert factorialWeights 6000 6250.
Proof. exact (rsB_blockCert_of_checkZ 6000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_6250_6500 : rsB_blockCert factorialWeights 6250 6500.
Proof. exact (rsB_blockCert_of_checkZ 6250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_6500_6750 : rsB_blockCert factorialWeights 6500 6750.
Proof. exact (rsB_blockCert_of_checkZ 6500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_6750_7000 : rsB_blockCert factorialWeights 6750 7000.
Proof. exact (rsB_blockCert_of_checkZ 6750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_7000_7250 : rsB_blockCert factorialWeights 7000 7250.
Proof. exact (rsB_blockCert_of_checkZ 7000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_7250_7500 : rsB_blockCert factorialWeights 7250 7500.
Proof. exact (rsB_blockCert_of_checkZ 7250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_7500_7750 : rsB_blockCert factorialWeights 7500 7750.
Proof. exact (rsB_blockCert_of_checkZ 7500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_7750_8000 : rsB_blockCert factorialWeights 7750 8000.
Proof. exact (rsB_blockCert_of_checkZ 7750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_8000_8250 : rsB_blockCert factorialWeights 8000 8250.
Proof. exact (rsB_blockCert_of_checkZ 8000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_8250_8500 : rsB_blockCert factorialWeights 8250 8500.
Proof. exact (rsB_blockCert_of_checkZ 8250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_8500_8750 : rsB_blockCert factorialWeights 8500 8750.
Proof. exact (rsB_blockCert_of_checkZ 8500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_8750_9000 : rsB_blockCert factorialWeights 8750 9000.
Proof. exact (rsB_blockCert_of_checkZ 8750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_9000_9250 : rsB_blockCert factorialWeights 9000 9250.
Proof. exact (rsB_blockCert_of_checkZ 9000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_9250_9500 : rsB_blockCert factorialWeights 9250 9500.
Proof. exact (rsB_blockCert_of_checkZ 9250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_9500_9750 : rsB_blockCert factorialWeights 9500 9750.
Proof. exact (rsB_blockCert_of_checkZ 9500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_9750_10000 : rsB_blockCert factorialWeights 9750 10000.
Proof. exact (rsB_blockCert_of_checkZ 9750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_10000_10250 : rsB_blockCert factorialWeights 10000 10250.
Proof. exact (rsB_blockCert_of_checkZ 10000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_10250_10500 : rsB_blockCert factorialWeights 10250 10500.
Proof. exact (rsB_blockCert_of_checkZ 10250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_10500_10750 : rsB_blockCert factorialWeights 10500 10750.
Proof. exact (rsB_blockCert_of_checkZ 10500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_10750_11000 : rsB_blockCert factorialWeights 10750 11000.
Proof. exact (rsB_blockCert_of_checkZ 10750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_11000_11250 : rsB_blockCert factorialWeights 11000 11250.
Proof. exact (rsB_blockCert_of_checkZ 11000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_11250_11500 : rsB_blockCert factorialWeights 11250 11500.
Proof. exact (rsB_blockCert_of_checkZ 11250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_11500_11750 : rsB_blockCert factorialWeights 11500 11750.
Proof. exact (rsB_blockCert_of_checkZ 11500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_11750_12000 : rsB_blockCert factorialWeights 11750 12000.
Proof. exact (rsB_blockCert_of_checkZ 11750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_12000_12250 : rsB_blockCert factorialWeights 12000 12250.
Proof. exact (rsB_blockCert_of_checkZ 12000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_12250_12500 : rsB_blockCert factorialWeights 12250 12500.
Proof. exact (rsB_blockCert_of_checkZ 12250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_12500_12750 : rsB_blockCert factorialWeights 12500 12750.
Proof. exact (rsB_blockCert_of_checkZ 12500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_12750_13000 : rsB_blockCert factorialWeights 12750 13000.
Proof. exact (rsB_blockCert_of_checkZ 12750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_13000_13250 : rsB_blockCert factorialWeights 13000 13250.
Proof. exact (rsB_blockCert_of_checkZ 13000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_13250_13500 : rsB_blockCert factorialWeights 13250 13500.
Proof. exact (rsB_blockCert_of_checkZ 13250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_13500_13750 : rsB_blockCert factorialWeights 13500 13750.
Proof. exact (rsB_blockCert_of_checkZ 13500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_13750_14000 : rsB_blockCert factorialWeights 13750 14000.
Proof. exact (rsB_blockCert_of_checkZ 13750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_14000_14250 : rsB_blockCert factorialWeights 14000 14250.
Proof. exact (rsB_blockCert_of_checkZ 14000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_14250_14500 : rsB_blockCert factorialWeights 14250 14500.
Proof. exact (rsB_blockCert_of_checkZ 14250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_14500_14750 : rsB_blockCert factorialWeights 14500 14750.
Proof. exact (rsB_blockCert_of_checkZ 14500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_14750_15000 : rsB_blockCert factorialWeights 14750 15000.
Proof. exact (rsB_blockCert_of_checkZ 14750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_15000_15250 : rsB_blockCert factorialWeights 15000 15250.
Proof. exact (rsB_blockCert_of_checkZ 15000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_15250_15500 : rsB_blockCert factorialWeights 15250 15500.
Proof. exact (rsB_blockCert_of_checkZ 15250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_15500_15750 : rsB_blockCert factorialWeights 15500 15750.
Proof. exact (rsB_blockCert_of_checkZ 15500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_15750_16000 : rsB_blockCert factorialWeights 15750 16000.
Proof. exact (rsB_blockCert_of_checkZ 15750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_16000_16250 : rsB_blockCert factorialWeights 16000 16250.
Proof. exact (rsB_blockCert_of_checkZ 16000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_16250_16500 : rsB_blockCert factorialWeights 16250 16500.
Proof. exact (rsB_blockCert_of_checkZ 16250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_16500_16750 : rsB_blockCert factorialWeights 16500 16750.
Proof. exact (rsB_blockCert_of_checkZ 16500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_16750_17000 : rsB_blockCert factorialWeights 16750 17000.
Proof. exact (rsB_blockCert_of_checkZ 16750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_17000_17250 : rsB_blockCert factorialWeights 17000 17250.
Proof. exact (rsB_blockCert_of_checkZ 17000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_17250_17500 : rsB_blockCert factorialWeights 17250 17500.
Proof. exact (rsB_blockCert_of_checkZ 17250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_17500_17750 : rsB_blockCert factorialWeights 17500 17750.
Proof. exact (rsB_blockCert_of_checkZ 17500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_17750_18000 : rsB_blockCert factorialWeights 17750 18000.
Proof. exact (rsB_blockCert_of_checkZ 17750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_18000_18250 : rsB_blockCert factorialWeights 18000 18250.
Proof. exact (rsB_blockCert_of_checkZ 18000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_18250_18500 : rsB_blockCert factorialWeights 18250 18500.
Proof. exact (rsB_blockCert_of_checkZ 18250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_18500_18750 : rsB_blockCert factorialWeights 18500 18750.
Proof. exact (rsB_blockCert_of_checkZ 18500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_18750_19000 : rsB_blockCert factorialWeights 18750 19000.
Proof. exact (rsB_blockCert_of_checkZ 18750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_19000_19250 : rsB_blockCert factorialWeights 19000 19250.
Proof. exact (rsB_blockCert_of_checkZ 19000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_19250_19500 : rsB_blockCert factorialWeights 19250 19500.
Proof. exact (rsB_blockCert_of_checkZ 19250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_19500_19750 : rsB_blockCert factorialWeights 19500 19750.
Proof. exact (rsB_blockCert_of_checkZ 19500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_19750_20000 : rsB_blockCert factorialWeights 19750 20000.
Proof. exact (rsB_blockCert_of_checkZ 19750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_20000_20250 : rsB_blockCert factorialWeights 20000 20250.
Proof. exact (rsB_blockCert_of_checkZ 20000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_20250_20500 : rsB_blockCert factorialWeights 20250 20500.
Proof. exact (rsB_blockCert_of_checkZ 20250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_20500_20750 : rsB_blockCert factorialWeights 20500 20750.
Proof. exact (rsB_blockCert_of_checkZ 20500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_20750_21000 : rsB_blockCert factorialWeights 20750 21000.
Proof. exact (rsB_blockCert_of_checkZ 20750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_21000_21250 : rsB_blockCert factorialWeights 21000 21250.
Proof. exact (rsB_blockCert_of_checkZ 21000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_21250_21500 : rsB_blockCert factorialWeights 21250 21500.
Proof. exact (rsB_blockCert_of_checkZ 21250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_21500_21750 : rsB_blockCert factorialWeights 21500 21750.
Proof. exact (rsB_blockCert_of_checkZ 21500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_21750_22000 : rsB_blockCert factorialWeights 21750 22000.
Proof. exact (rsB_blockCert_of_checkZ 21750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_22000_22250 : rsB_blockCert factorialWeights 22000 22250.
Proof. exact (rsB_blockCert_of_checkZ 22000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_22250_22500 : rsB_blockCert factorialWeights 22250 22500.
Proof. exact (rsB_blockCert_of_checkZ 22250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_22500_22750 : rsB_blockCert factorialWeights 22500 22750.
Proof. exact (rsB_blockCert_of_checkZ 22500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_22750_23000 : rsB_blockCert factorialWeights 22750 23000.
Proof. exact (rsB_blockCert_of_checkZ 22750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_23000_23250 : rsB_blockCert factorialWeights 23000 23250.
Proof. exact (rsB_blockCert_of_checkZ 23000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_23250_23500 : rsB_blockCert factorialWeights 23250 23500.
Proof. exact (rsB_blockCert_of_checkZ 23250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_23500_23750 : rsB_blockCert factorialWeights 23500 23750.
Proof. exact (rsB_blockCert_of_checkZ 23500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_23750_24000 : rsB_blockCert factorialWeights 23750 24000.
Proof. exact (rsB_blockCert_of_checkZ 23750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_24000_24250 : rsB_blockCert factorialWeights 24000 24250.
Proof. exact (rsB_blockCert_of_checkZ 24000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_24250_24500 : rsB_blockCert factorialWeights 24250 24500.
Proof. exact (rsB_blockCert_of_checkZ 24250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_24500_24750 : rsB_blockCert factorialWeights 24500 24750.
Proof. exact (rsB_blockCert_of_checkZ 24500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_24750_25000 : rsB_blockCert factorialWeights 24750 25000.
Proof. exact (rsB_blockCert_of_checkZ 24750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_25000_25250 : rsB_blockCert factorialWeights 25000 25250.
Proof. exact (rsB_blockCert_of_checkZ 25000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_25250_25500 : rsB_blockCert factorialWeights 25250 25500.
Proof. exact (rsB_blockCert_of_checkZ 25250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_25500_25750 : rsB_blockCert factorialWeights 25500 25750.
Proof. exact (rsB_blockCert_of_checkZ 25500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_25750_26000 : rsB_blockCert factorialWeights 25750 26000.
Proof. exact (rsB_blockCert_of_checkZ 25750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_26000_26250 : rsB_blockCert factorialWeights 26000 26250.
Proof. exact (rsB_blockCert_of_checkZ 26000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_26250_26500 : rsB_blockCert factorialWeights 26250 26500.
Proof. exact (rsB_blockCert_of_checkZ 26250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_26500_26750 : rsB_blockCert factorialWeights 26500 26750.
Proof. exact (rsB_blockCert_of_checkZ 26500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_26750_27000 : rsB_blockCert factorialWeights 26750 27000.
Proof. exact (rsB_blockCert_of_checkZ 26750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_27000_27250 : rsB_blockCert factorialWeights 27000 27250.
Proof. exact (rsB_blockCert_of_checkZ 27000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_27250_27500 : rsB_blockCert factorialWeights 27250 27500.
Proof. exact (rsB_blockCert_of_checkZ 27250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_27500_27750 : rsB_blockCert factorialWeights 27500 27750.
Proof. exact (rsB_blockCert_of_checkZ 27500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_27750_28000 : rsB_blockCert factorialWeights 27750 28000.
Proof. exact (rsB_blockCert_of_checkZ 27750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_28000_28250 : rsB_blockCert factorialWeights 28000 28250.
Proof. exact (rsB_blockCert_of_checkZ 28000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_28250_28500 : rsB_blockCert factorialWeights 28250 28500.
Proof. exact (rsB_blockCert_of_checkZ 28250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_28500_28750 : rsB_blockCert factorialWeights 28500 28750.
Proof. exact (rsB_blockCert_of_checkZ 28500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_28750_29000 : rsB_blockCert factorialWeights 28750 29000.
Proof. exact (rsB_blockCert_of_checkZ 28750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_29000_29250 : rsB_blockCert factorialWeights 29000 29250.
Proof. exact (rsB_blockCert_of_checkZ 29000 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_29250_29500 : rsB_blockCert factorialWeights 29250 29500.
Proof. exact (rsB_blockCert_of_checkZ 29250 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_29500_29750 : rsB_blockCert factorialWeights 29500 29750.
Proof. exact (rsB_blockCert_of_checkZ 29500 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_29750_30000 : rsB_blockCert factorialWeights 29750 30000.
Proof. exact (rsB_blockCert_of_checkZ 29750 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_30000_30030 : rsB_blockCert factorialWeights 30000 30030.
Proof. exact (rsB_blockCert_of_checkZ 30000 30 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_join_250_750 : rsB_blockCert factorialWeights 250 750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_250_500 factorial_block_500_750). Qed.
Lemma factorial_join_0_750 : rsB_blockCert factorialWeights 0 750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_0_250 factorial_join_250_750). Qed.
Lemma factorial_join_750_1250 : rsB_blockCert factorialWeights 750 1250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_750_1000 factorial_block_1000_1250). Qed.
Lemma factorial_join_1250_1750 : rsB_blockCert factorialWeights 1250 1750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_1250_1500 factorial_block_1500_1750). Qed.
Lemma factorial_join_750_1750 : rsB_blockCert factorialWeights 750 1750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_750_1250 factorial_join_1250_1750). Qed.
Lemma factorial_join_0_1750 : rsB_blockCert factorialWeights 0 1750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_750 factorial_join_750_1750). Qed.
Lemma factorial_join_1750_2250 : rsB_blockCert factorialWeights 1750 2250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_1750_2000 factorial_block_2000_2250). Qed.
Lemma factorial_join_2250_2750 : rsB_blockCert factorialWeights 2250 2750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_2250_2500 factorial_block_2500_2750). Qed.
Lemma factorial_join_1750_2750 : rsB_blockCert factorialWeights 1750 2750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_1750_2250 factorial_join_2250_2750). Qed.
Lemma factorial_join_2750_3250 : rsB_blockCert factorialWeights 2750 3250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_2750_3000 factorial_block_3000_3250). Qed.
Lemma factorial_join_3250_3750 : rsB_blockCert factorialWeights 3250 3750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_3250_3500 factorial_block_3500_3750). Qed.
Lemma factorial_join_2750_3750 : rsB_blockCert factorialWeights 2750 3750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_2750_3250 factorial_join_3250_3750). Qed.
Lemma factorial_join_1750_3750 : rsB_blockCert factorialWeights 1750 3750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_1750_2750 factorial_join_2750_3750). Qed.
Lemma factorial_join_0_3750 : rsB_blockCert factorialWeights 0 3750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_1750 factorial_join_1750_3750). Qed.
Lemma factorial_join_4000_4500 : rsB_blockCert factorialWeights 4000 4500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_4000_4250 factorial_block_4250_4500). Qed.
Lemma factorial_join_3750_4500 : rsB_blockCert factorialWeights 3750 4500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_3750_4000 factorial_join_4000_4500). Qed.
Lemma factorial_join_4500_5000 : rsB_blockCert factorialWeights 4500 5000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_4500_4750 factorial_block_4750_5000). Qed.
Lemma factorial_join_5000_5500 : rsB_blockCert factorialWeights 5000 5500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_5000_5250 factorial_block_5250_5500). Qed.
Lemma factorial_join_4500_5500 : rsB_blockCert factorialWeights 4500 5500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_4500_5000 factorial_join_5000_5500). Qed.
Lemma factorial_join_3750_5500 : rsB_blockCert factorialWeights 3750 5500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_3750_4500 factorial_join_4500_5500). Qed.
Lemma factorial_join_5500_6000 : rsB_blockCert factorialWeights 5500 6000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_5500_5750 factorial_block_5750_6000). Qed.
Lemma factorial_join_6000_6500 : rsB_blockCert factorialWeights 6000 6500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_6000_6250 factorial_block_6250_6500). Qed.
Lemma factorial_join_5500_6500 : rsB_blockCert factorialWeights 5500 6500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_5500_6000 factorial_join_6000_6500). Qed.
Lemma factorial_join_6500_7000 : rsB_blockCert factorialWeights 6500 7000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_6500_6750 factorial_block_6750_7000). Qed.
Lemma factorial_join_7000_7500 : rsB_blockCert factorialWeights 7000 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_7000_7250 factorial_block_7250_7500). Qed.
Lemma factorial_join_6500_7500 : rsB_blockCert factorialWeights 6500 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_6500_7000 factorial_join_7000_7500). Qed.
Lemma factorial_join_5500_7500 : rsB_blockCert factorialWeights 5500 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_5500_6500 factorial_join_6500_7500). Qed.
Lemma factorial_join_3750_7500 : rsB_blockCert factorialWeights 3750 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_3750_5500 factorial_join_5500_7500). Qed.
Lemma factorial_join_0_7500 : rsB_blockCert factorialWeights 0 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_3750 factorial_join_3750_7500). Qed.
Lemma factorial_join_7750_8250 : rsB_blockCert factorialWeights 7750 8250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_7750_8000 factorial_block_8000_8250). Qed.
Lemma factorial_join_7500_8250 : rsB_blockCert factorialWeights 7500 8250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_7500_7750 factorial_join_7750_8250). Qed.
Lemma factorial_join_8250_8750 : rsB_blockCert factorialWeights 8250 8750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_8250_8500 factorial_block_8500_8750). Qed.
Lemma factorial_join_8750_9250 : rsB_blockCert factorialWeights 8750 9250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_8750_9000 factorial_block_9000_9250). Qed.
Lemma factorial_join_8250_9250 : rsB_blockCert factorialWeights 8250 9250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_8250_8750 factorial_join_8750_9250). Qed.
Lemma factorial_join_7500_9250 : rsB_blockCert factorialWeights 7500 9250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_7500_8250 factorial_join_8250_9250). Qed.
Lemma factorial_join_9250_9750 : rsB_blockCert factorialWeights 9250 9750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_9250_9500 factorial_block_9500_9750). Qed.
Lemma factorial_join_9750_10250 : rsB_blockCert factorialWeights 9750 10250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_9750_10000 factorial_block_10000_10250). Qed.
Lemma factorial_join_9250_10250 : rsB_blockCert factorialWeights 9250 10250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_9250_9750 factorial_join_9750_10250). Qed.
Lemma factorial_join_10250_10750 : rsB_blockCert factorialWeights 10250 10750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_10250_10500 factorial_block_10500_10750). Qed.
Lemma factorial_join_10750_11250 : rsB_blockCert factorialWeights 10750 11250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_10750_11000 factorial_block_11000_11250). Qed.
Lemma factorial_join_10250_11250 : rsB_blockCert factorialWeights 10250 11250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_10250_10750 factorial_join_10750_11250). Qed.
Lemma factorial_join_9250_11250 : rsB_blockCert factorialWeights 9250 11250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_9250_10250 factorial_join_10250_11250). Qed.
Lemma factorial_join_7500_11250 : rsB_blockCert factorialWeights 7500 11250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_7500_9250 factorial_join_9250_11250). Qed.
Lemma factorial_join_11500_12000 : rsB_blockCert factorialWeights 11500 12000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_11500_11750 factorial_block_11750_12000). Qed.
Lemma factorial_join_11250_12000 : rsB_blockCert factorialWeights 11250 12000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_11250_11500 factorial_join_11500_12000). Qed.
Lemma factorial_join_12000_12500 : rsB_blockCert factorialWeights 12000 12500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_12000_12250 factorial_block_12250_12500). Qed.
Lemma factorial_join_12500_13000 : rsB_blockCert factorialWeights 12500 13000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_12500_12750 factorial_block_12750_13000). Qed.
Lemma factorial_join_12000_13000 : rsB_blockCert factorialWeights 12000 13000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_12000_12500 factorial_join_12500_13000). Qed.
Lemma factorial_join_11250_13000 : rsB_blockCert factorialWeights 11250 13000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_11250_12000 factorial_join_12000_13000). Qed.
Lemma factorial_join_13000_13500 : rsB_blockCert factorialWeights 13000 13500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_13000_13250 factorial_block_13250_13500). Qed.
Lemma factorial_join_13500_14000 : rsB_blockCert factorialWeights 13500 14000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_13500_13750 factorial_block_13750_14000). Qed.
Lemma factorial_join_13000_14000 : rsB_blockCert factorialWeights 13000 14000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_13000_13500 factorial_join_13500_14000). Qed.
Lemma factorial_join_14000_14500 : rsB_blockCert factorialWeights 14000 14500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_14000_14250 factorial_block_14250_14500). Qed.
Lemma factorial_join_14500_15000 : rsB_blockCert factorialWeights 14500 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_14500_14750 factorial_block_14750_15000). Qed.
Lemma factorial_join_14000_15000 : rsB_blockCert factorialWeights 14000 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_14000_14500 factorial_join_14500_15000). Qed.
Lemma factorial_join_13000_15000 : rsB_blockCert factorialWeights 13000 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_13000_14000 factorial_join_14000_15000). Qed.
Lemma factorial_join_11250_15000 : rsB_blockCert factorialWeights 11250 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_11250_13000 factorial_join_13000_15000). Qed.
Lemma factorial_join_7500_15000 : rsB_blockCert factorialWeights 7500 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_7500_11250 factorial_join_11250_15000). Qed.
Lemma factorial_join_0_15000 : rsB_blockCert factorialWeights 0 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_7500 factorial_join_7500_15000). Qed.
Lemma factorial_join_15250_15750 : rsB_blockCert factorialWeights 15250 15750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_15250_15500 factorial_block_15500_15750). Qed.
Lemma factorial_join_15000_15750 : rsB_blockCert factorialWeights 15000 15750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_15000_15250 factorial_join_15250_15750). Qed.
Lemma factorial_join_15750_16250 : rsB_blockCert factorialWeights 15750 16250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_15750_16000 factorial_block_16000_16250). Qed.
Lemma factorial_join_16250_16750 : rsB_blockCert factorialWeights 16250 16750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_16250_16500 factorial_block_16500_16750). Qed.
Lemma factorial_join_15750_16750 : rsB_blockCert factorialWeights 15750 16750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15750_16250 factorial_join_16250_16750). Qed.
Lemma factorial_join_15000_16750 : rsB_blockCert factorialWeights 15000 16750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15000_15750 factorial_join_15750_16750). Qed.
Lemma factorial_join_16750_17250 : rsB_blockCert factorialWeights 16750 17250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_16750_17000 factorial_block_17000_17250). Qed.
Lemma factorial_join_17250_17750 : rsB_blockCert factorialWeights 17250 17750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_17250_17500 factorial_block_17500_17750). Qed.
Lemma factorial_join_16750_17750 : rsB_blockCert factorialWeights 16750 17750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_16750_17250 factorial_join_17250_17750). Qed.
Lemma factorial_join_17750_18250 : rsB_blockCert factorialWeights 17750 18250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_17750_18000 factorial_block_18000_18250). Qed.
Lemma factorial_join_18250_18750 : rsB_blockCert factorialWeights 18250 18750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_18250_18500 factorial_block_18500_18750). Qed.
Lemma factorial_join_17750_18750 : rsB_blockCert factorialWeights 17750 18750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_17750_18250 factorial_join_18250_18750). Qed.
Lemma factorial_join_16750_18750 : rsB_blockCert factorialWeights 16750 18750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_16750_17750 factorial_join_17750_18750). Qed.
Lemma factorial_join_15000_18750 : rsB_blockCert factorialWeights 15000 18750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15000_16750 factorial_join_16750_18750). Qed.
Lemma factorial_join_19000_19500 : rsB_blockCert factorialWeights 19000 19500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_19000_19250 factorial_block_19250_19500). Qed.
Lemma factorial_join_18750_19500 : rsB_blockCert factorialWeights 18750 19500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_18750_19000 factorial_join_19000_19500). Qed.
Lemma factorial_join_19500_20000 : rsB_blockCert factorialWeights 19500 20000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_19500_19750 factorial_block_19750_20000). Qed.
Lemma factorial_join_20000_20500 : rsB_blockCert factorialWeights 20000 20500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_20000_20250 factorial_block_20250_20500). Qed.
Lemma factorial_join_19500_20500 : rsB_blockCert factorialWeights 19500 20500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_19500_20000 factorial_join_20000_20500). Qed.
Lemma factorial_join_18750_20500 : rsB_blockCert factorialWeights 18750 20500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_18750_19500 factorial_join_19500_20500). Qed.
Lemma factorial_join_20500_21000 : rsB_blockCert factorialWeights 20500 21000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_20500_20750 factorial_block_20750_21000). Qed.
Lemma factorial_join_21000_21500 : rsB_blockCert factorialWeights 21000 21500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_21000_21250 factorial_block_21250_21500). Qed.
Lemma factorial_join_20500_21500 : rsB_blockCert factorialWeights 20500 21500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_20500_21000 factorial_join_21000_21500). Qed.
Lemma factorial_join_21500_22000 : rsB_blockCert factorialWeights 21500 22000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_21500_21750 factorial_block_21750_22000). Qed.
Lemma factorial_join_22000_22500 : rsB_blockCert factorialWeights 22000 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_22000_22250 factorial_block_22250_22500). Qed.
Lemma factorial_join_21500_22500 : rsB_blockCert factorialWeights 21500 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_21500_22000 factorial_join_22000_22500). Qed.
Lemma factorial_join_20500_22500 : rsB_blockCert factorialWeights 20500 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_20500_21500 factorial_join_21500_22500). Qed.
Lemma factorial_join_18750_22500 : rsB_blockCert factorialWeights 18750 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_18750_20500 factorial_join_20500_22500). Qed.
Lemma factorial_join_15000_22500 : rsB_blockCert factorialWeights 15000 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15000_18750 factorial_join_18750_22500). Qed.
Lemma factorial_join_22750_23250 : rsB_blockCert factorialWeights 22750 23250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_22750_23000 factorial_block_23000_23250). Qed.
Lemma factorial_join_22500_23250 : rsB_blockCert factorialWeights 22500 23250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_22500_22750 factorial_join_22750_23250). Qed.
Lemma factorial_join_23250_23750 : rsB_blockCert factorialWeights 23250 23750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_23250_23500 factorial_block_23500_23750). Qed.
Lemma factorial_join_23750_24250 : rsB_blockCert factorialWeights 23750 24250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_23750_24000 factorial_block_24000_24250). Qed.
Lemma factorial_join_23250_24250 : rsB_blockCert factorialWeights 23250 24250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_23250_23750 factorial_join_23750_24250). Qed.
Lemma factorial_join_22500_24250 : rsB_blockCert factorialWeights 22500 24250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_22500_23250 factorial_join_23250_24250). Qed.
Lemma factorial_join_24250_24750 : rsB_blockCert factorialWeights 24250 24750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_24250_24500 factorial_block_24500_24750). Qed.
Lemma factorial_join_24750_25250 : rsB_blockCert factorialWeights 24750 25250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_24750_25000 factorial_block_25000_25250). Qed.
Lemma factorial_join_24250_25250 : rsB_blockCert factorialWeights 24250 25250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_24250_24750 factorial_join_24750_25250). Qed.
Lemma factorial_join_25250_25750 : rsB_blockCert factorialWeights 25250 25750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_25250_25500 factorial_block_25500_25750). Qed.
Lemma factorial_join_25750_26250 : rsB_blockCert factorialWeights 25750 26250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_25750_26000 factorial_block_26000_26250). Qed.
Lemma factorial_join_25250_26250 : rsB_blockCert factorialWeights 25250 26250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_25250_25750 factorial_join_25750_26250). Qed.
Lemma factorial_join_24250_26250 : rsB_blockCert factorialWeights 24250 26250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_24250_25250 factorial_join_25250_26250). Qed.
Lemma factorial_join_22500_26250 : rsB_blockCert factorialWeights 22500 26250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_22500_24250 factorial_join_24250_26250). Qed.
Lemma factorial_join_26250_26750 : rsB_blockCert factorialWeights 26250 26750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_26250_26500 factorial_block_26500_26750). Qed.
Lemma factorial_join_26750_27250 : rsB_blockCert factorialWeights 26750 27250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_26750_27000 factorial_block_27000_27250). Qed.
Lemma factorial_join_26250_27250 : rsB_blockCert factorialWeights 26250 27250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_26250_26750 factorial_join_26750_27250). Qed.
Lemma factorial_join_27250_27750 : rsB_blockCert factorialWeights 27250 27750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_27250_27500 factorial_block_27500_27750). Qed.
Lemma factorial_join_27750_28250 : rsB_blockCert factorialWeights 27750 28250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_27750_28000 factorial_block_28000_28250). Qed.
Lemma factorial_join_27250_28250 : rsB_blockCert factorialWeights 27250 28250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_27250_27750 factorial_join_27750_28250). Qed.
Lemma factorial_join_26250_28250 : rsB_blockCert factorialWeights 26250 28250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_26250_27250 factorial_join_27250_28250). Qed.
Lemma factorial_join_28250_28750 : rsB_blockCert factorialWeights 28250 28750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_28250_28500 factorial_block_28500_28750). Qed.
Lemma factorial_join_28750_29250 : rsB_blockCert factorialWeights 28750 29250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_28750_29000 factorial_block_29000_29250). Qed.
Lemma factorial_join_28250_29250 : rsB_blockCert factorialWeights 28250 29250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_28250_28750 factorial_join_28750_29250). Qed.
Lemma factorial_join_29250_29750 : rsB_blockCert factorialWeights 29250 29750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_29250_29500 factorial_block_29500_29750). Qed.
Lemma factorial_join_29750_30030 : rsB_blockCert factorialWeights 29750 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_29750_30000 factorial_block_30000_30030). Qed.
Lemma factorial_join_29250_30030 : rsB_blockCert factorialWeights 29250 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_29250_29750 factorial_join_29750_30030). Qed.
Lemma factorial_join_28250_30030 : rsB_blockCert factorialWeights 28250 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_28250_29250 factorial_join_29250_30030). Qed.
Lemma factorial_join_26250_30030 : rsB_blockCert factorialWeights 26250 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_26250_28250 factorial_join_28250_30030). Qed.
Lemma factorial_join_22500_30030 : rsB_blockCert factorialWeights 22500 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_22500_26250 factorial_join_26250_30030). Qed.
Lemma factorial_join_15000_30030 : rsB_blockCert factorialWeights 15000 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15000_22500 factorial_join_22500_30030). Qed.

(* Donor face (RosserSchoenfeld/RS12/FactorialData00.lean, line 2060,
   namespace RS12Factorial): the certificate table carries the block
   certificate on the interval from 0 to 30030, the first of the three
   certificate shards of the period.  On this surface the statement is
   the block certificate rsB_blockCert of this leaf, the donor
   statement with its two orders and its bound carried by Set.  The
   proof is the donor proof: the join of the two halves of the shard. *)
Theorem factorial_certificate_00 : rsB_blockCert factorialWeights 0 30030.
Proof.
  exact (floorBlock_join factorialWeights 0 15000 30030
           factorial_join_0_15000 factorial_join_15000_30030).
Qed.

(* The second certificate shard of the donor (FactorialData05.lean, lines
   13 to 2062): the interval from 150150 to 180180 is tiled by 121
   blocks, 120 of 250 points and one of 30 points; 119 joins compose
   them, and the roster face is the last join.  The blocks and the
   joins are those of the first shard, shifted by 150150; the names and
   the order are those of the donor file. *)
Lemma factorial_block_150150_150400 : rsB_blockCert factorialWeights 150150 150400.
Proof. exact (rsB_blockCert_of_checkZ 150150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_150400_150650 : rsB_blockCert factorialWeights 150400 150650.
Proof. exact (rsB_blockCert_of_checkZ 150400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_150650_150900 : rsB_blockCert factorialWeights 150650 150900.
Proof. exact (rsB_blockCert_of_checkZ 150650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_150900_151150 : rsB_blockCert factorialWeights 150900 151150.
Proof. exact (rsB_blockCert_of_checkZ 150900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_151150_151400 : rsB_blockCert factorialWeights 151150 151400.
Proof. exact (rsB_blockCert_of_checkZ 151150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_151400_151650 : rsB_blockCert factorialWeights 151400 151650.
Proof. exact (rsB_blockCert_of_checkZ 151400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_151650_151900 : rsB_blockCert factorialWeights 151650 151900.
Proof. exact (rsB_blockCert_of_checkZ 151650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_151900_152150 : rsB_blockCert factorialWeights 151900 152150.
Proof. exact (rsB_blockCert_of_checkZ 151900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_152150_152400 : rsB_blockCert factorialWeights 152150 152400.
Proof. exact (rsB_blockCert_of_checkZ 152150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_152400_152650 : rsB_blockCert factorialWeights 152400 152650.
Proof. exact (rsB_blockCert_of_checkZ 152400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_152650_152900 : rsB_blockCert factorialWeights 152650 152900.
Proof. exact (rsB_blockCert_of_checkZ 152650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_152900_153150 : rsB_blockCert factorialWeights 152900 153150.
Proof. exact (rsB_blockCert_of_checkZ 152900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_153150_153400 : rsB_blockCert factorialWeights 153150 153400.
Proof. exact (rsB_blockCert_of_checkZ 153150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_153400_153650 : rsB_blockCert factorialWeights 153400 153650.
Proof. exact (rsB_blockCert_of_checkZ 153400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_153650_153900 : rsB_blockCert factorialWeights 153650 153900.
Proof. exact (rsB_blockCert_of_checkZ 153650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_153900_154150 : rsB_blockCert factorialWeights 153900 154150.
Proof. exact (rsB_blockCert_of_checkZ 153900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_154150_154400 : rsB_blockCert factorialWeights 154150 154400.
Proof. exact (rsB_blockCert_of_checkZ 154150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_154400_154650 : rsB_blockCert factorialWeights 154400 154650.
Proof. exact (rsB_blockCert_of_checkZ 154400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_154650_154900 : rsB_blockCert factorialWeights 154650 154900.
Proof. exact (rsB_blockCert_of_checkZ 154650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_154900_155150 : rsB_blockCert factorialWeights 154900 155150.
Proof. exact (rsB_blockCert_of_checkZ 154900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_155150_155400 : rsB_blockCert factorialWeights 155150 155400.
Proof. exact (rsB_blockCert_of_checkZ 155150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_155400_155650 : rsB_blockCert factorialWeights 155400 155650.
Proof. exact (rsB_blockCert_of_checkZ 155400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_155650_155900 : rsB_blockCert factorialWeights 155650 155900.
Proof. exact (rsB_blockCert_of_checkZ 155650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_155900_156150 : rsB_blockCert factorialWeights 155900 156150.
Proof. exact (rsB_blockCert_of_checkZ 155900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_156150_156400 : rsB_blockCert factorialWeights 156150 156400.
Proof. exact (rsB_blockCert_of_checkZ 156150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_156400_156650 : rsB_blockCert factorialWeights 156400 156650.
Proof. exact (rsB_blockCert_of_checkZ 156400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_156650_156900 : rsB_blockCert factorialWeights 156650 156900.
Proof. exact (rsB_blockCert_of_checkZ 156650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_156900_157150 : rsB_blockCert factorialWeights 156900 157150.
Proof. exact (rsB_blockCert_of_checkZ 156900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_157150_157400 : rsB_blockCert factorialWeights 157150 157400.
Proof. exact (rsB_blockCert_of_checkZ 157150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_157400_157650 : rsB_blockCert factorialWeights 157400 157650.
Proof. exact (rsB_blockCert_of_checkZ 157400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_157650_157900 : rsB_blockCert factorialWeights 157650 157900.
Proof. exact (rsB_blockCert_of_checkZ 157650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_157900_158150 : rsB_blockCert factorialWeights 157900 158150.
Proof. exact (rsB_blockCert_of_checkZ 157900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_158150_158400 : rsB_blockCert factorialWeights 158150 158400.
Proof. exact (rsB_blockCert_of_checkZ 158150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_158400_158650 : rsB_blockCert factorialWeights 158400 158650.
Proof. exact (rsB_blockCert_of_checkZ 158400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_158650_158900 : rsB_blockCert factorialWeights 158650 158900.
Proof. exact (rsB_blockCert_of_checkZ 158650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_158900_159150 : rsB_blockCert factorialWeights 158900 159150.
Proof. exact (rsB_blockCert_of_checkZ 158900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_159150_159400 : rsB_blockCert factorialWeights 159150 159400.
Proof. exact (rsB_blockCert_of_checkZ 159150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_159400_159650 : rsB_blockCert factorialWeights 159400 159650.
Proof. exact (rsB_blockCert_of_checkZ 159400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_159650_159900 : rsB_blockCert factorialWeights 159650 159900.
Proof. exact (rsB_blockCert_of_checkZ 159650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_159900_160150 : rsB_blockCert factorialWeights 159900 160150.
Proof. exact (rsB_blockCert_of_checkZ 159900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_160150_160400 : rsB_blockCert factorialWeights 160150 160400.
Proof. exact (rsB_blockCert_of_checkZ 160150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_160400_160650 : rsB_blockCert factorialWeights 160400 160650.
Proof. exact (rsB_blockCert_of_checkZ 160400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_160650_160900 : rsB_blockCert factorialWeights 160650 160900.
Proof. exact (rsB_blockCert_of_checkZ 160650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_160900_161150 : rsB_blockCert factorialWeights 160900 161150.
Proof. exact (rsB_blockCert_of_checkZ 160900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_161150_161400 : rsB_blockCert factorialWeights 161150 161400.
Proof. exact (rsB_blockCert_of_checkZ 161150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_161400_161650 : rsB_blockCert factorialWeights 161400 161650.
Proof. exact (rsB_blockCert_of_checkZ 161400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_161650_161900 : rsB_blockCert factorialWeights 161650 161900.
Proof. exact (rsB_blockCert_of_checkZ 161650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_161900_162150 : rsB_blockCert factorialWeights 161900 162150.
Proof. exact (rsB_blockCert_of_checkZ 161900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_162150_162400 : rsB_blockCert factorialWeights 162150 162400.
Proof. exact (rsB_blockCert_of_checkZ 162150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_162400_162650 : rsB_blockCert factorialWeights 162400 162650.
Proof. exact (rsB_blockCert_of_checkZ 162400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_162650_162900 : rsB_blockCert factorialWeights 162650 162900.
Proof. exact (rsB_blockCert_of_checkZ 162650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_162900_163150 : rsB_blockCert factorialWeights 162900 163150.
Proof. exact (rsB_blockCert_of_checkZ 162900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_163150_163400 : rsB_blockCert factorialWeights 163150 163400.
Proof. exact (rsB_blockCert_of_checkZ 163150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_163400_163650 : rsB_blockCert factorialWeights 163400 163650.
Proof. exact (rsB_blockCert_of_checkZ 163400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_163650_163900 : rsB_blockCert factorialWeights 163650 163900.
Proof. exact (rsB_blockCert_of_checkZ 163650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_163900_164150 : rsB_blockCert factorialWeights 163900 164150.
Proof. exact (rsB_blockCert_of_checkZ 163900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_164150_164400 : rsB_blockCert factorialWeights 164150 164400.
Proof. exact (rsB_blockCert_of_checkZ 164150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_164400_164650 : rsB_blockCert factorialWeights 164400 164650.
Proof. exact (rsB_blockCert_of_checkZ 164400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_164650_164900 : rsB_blockCert factorialWeights 164650 164900.
Proof. exact (rsB_blockCert_of_checkZ 164650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_164900_165150 : rsB_blockCert factorialWeights 164900 165150.
Proof. exact (rsB_blockCert_of_checkZ 164900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_165150_165400 : rsB_blockCert factorialWeights 165150 165400.
Proof. exact (rsB_blockCert_of_checkZ 165150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_165400_165650 : rsB_blockCert factorialWeights 165400 165650.
Proof. exact (rsB_blockCert_of_checkZ 165400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_165650_165900 : rsB_blockCert factorialWeights 165650 165900.
Proof. exact (rsB_blockCert_of_checkZ 165650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_165900_166150 : rsB_blockCert factorialWeights 165900 166150.
Proof. exact (rsB_blockCert_of_checkZ 165900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_166150_166400 : rsB_blockCert factorialWeights 166150 166400.
Proof. exact (rsB_blockCert_of_checkZ 166150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_166400_166650 : rsB_blockCert factorialWeights 166400 166650.
Proof. exact (rsB_blockCert_of_checkZ 166400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_166650_166900 : rsB_blockCert factorialWeights 166650 166900.
Proof. exact (rsB_blockCert_of_checkZ 166650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_166900_167150 : rsB_blockCert factorialWeights 166900 167150.
Proof. exact (rsB_blockCert_of_checkZ 166900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_167150_167400 : rsB_blockCert factorialWeights 167150 167400.
Proof. exact (rsB_blockCert_of_checkZ 167150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_167400_167650 : rsB_blockCert factorialWeights 167400 167650.
Proof. exact (rsB_blockCert_of_checkZ 167400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_167650_167900 : rsB_blockCert factorialWeights 167650 167900.
Proof. exact (rsB_blockCert_of_checkZ 167650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_167900_168150 : rsB_blockCert factorialWeights 167900 168150.
Proof. exact (rsB_blockCert_of_checkZ 167900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_168150_168400 : rsB_blockCert factorialWeights 168150 168400.
Proof. exact (rsB_blockCert_of_checkZ 168150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_168400_168650 : rsB_blockCert factorialWeights 168400 168650.
Proof. exact (rsB_blockCert_of_checkZ 168400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_168650_168900 : rsB_blockCert factorialWeights 168650 168900.
Proof. exact (rsB_blockCert_of_checkZ 168650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_168900_169150 : rsB_blockCert factorialWeights 168900 169150.
Proof. exact (rsB_blockCert_of_checkZ 168900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_169150_169400 : rsB_blockCert factorialWeights 169150 169400.
Proof. exact (rsB_blockCert_of_checkZ 169150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_169400_169650 : rsB_blockCert factorialWeights 169400 169650.
Proof. exact (rsB_blockCert_of_checkZ 169400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_169650_169900 : rsB_blockCert factorialWeights 169650 169900.
Proof. exact (rsB_blockCert_of_checkZ 169650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_169900_170150 : rsB_blockCert factorialWeights 169900 170150.
Proof. exact (rsB_blockCert_of_checkZ 169900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_170150_170400 : rsB_blockCert factorialWeights 170150 170400.
Proof. exact (rsB_blockCert_of_checkZ 170150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_170400_170650 : rsB_blockCert factorialWeights 170400 170650.
Proof. exact (rsB_blockCert_of_checkZ 170400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_170650_170900 : rsB_blockCert factorialWeights 170650 170900.
Proof. exact (rsB_blockCert_of_checkZ 170650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_170900_171150 : rsB_blockCert factorialWeights 170900 171150.
Proof. exact (rsB_blockCert_of_checkZ 170900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_171150_171400 : rsB_blockCert factorialWeights 171150 171400.
Proof. exact (rsB_blockCert_of_checkZ 171150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_171400_171650 : rsB_blockCert factorialWeights 171400 171650.
Proof. exact (rsB_blockCert_of_checkZ 171400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_171650_171900 : rsB_blockCert factorialWeights 171650 171900.
Proof. exact (rsB_blockCert_of_checkZ 171650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_171900_172150 : rsB_blockCert factorialWeights 171900 172150.
Proof. exact (rsB_blockCert_of_checkZ 171900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_172150_172400 : rsB_blockCert factorialWeights 172150 172400.
Proof. exact (rsB_blockCert_of_checkZ 172150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_172400_172650 : rsB_blockCert factorialWeights 172400 172650.
Proof. exact (rsB_blockCert_of_checkZ 172400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_172650_172900 : rsB_blockCert factorialWeights 172650 172900.
Proof. exact (rsB_blockCert_of_checkZ 172650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_172900_173150 : rsB_blockCert factorialWeights 172900 173150.
Proof. exact (rsB_blockCert_of_checkZ 172900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_173150_173400 : rsB_blockCert factorialWeights 173150 173400.
Proof. exact (rsB_blockCert_of_checkZ 173150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_173400_173650 : rsB_blockCert factorialWeights 173400 173650.
Proof. exact (rsB_blockCert_of_checkZ 173400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_173650_173900 : rsB_blockCert factorialWeights 173650 173900.
Proof. exact (rsB_blockCert_of_checkZ 173650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_173900_174150 : rsB_blockCert factorialWeights 173900 174150.
Proof. exact (rsB_blockCert_of_checkZ 173900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_174150_174400 : rsB_blockCert factorialWeights 174150 174400.
Proof. exact (rsB_blockCert_of_checkZ 174150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_174400_174650 : rsB_blockCert factorialWeights 174400 174650.
Proof. exact (rsB_blockCert_of_checkZ 174400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_174650_174900 : rsB_blockCert factorialWeights 174650 174900.
Proof. exact (rsB_blockCert_of_checkZ 174650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_174900_175150 : rsB_blockCert factorialWeights 174900 175150.
Proof. exact (rsB_blockCert_of_checkZ 174900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_175150_175400 : rsB_blockCert factorialWeights 175150 175400.
Proof. exact (rsB_blockCert_of_checkZ 175150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_175400_175650 : rsB_blockCert factorialWeights 175400 175650.
Proof. exact (rsB_blockCert_of_checkZ 175400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_175650_175900 : rsB_blockCert factorialWeights 175650 175900.
Proof. exact (rsB_blockCert_of_checkZ 175650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_175900_176150 : rsB_blockCert factorialWeights 175900 176150.
Proof. exact (rsB_blockCert_of_checkZ 175900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_176150_176400 : rsB_blockCert factorialWeights 176150 176400.
Proof. exact (rsB_blockCert_of_checkZ 176150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_176400_176650 : rsB_blockCert factorialWeights 176400 176650.
Proof. exact (rsB_blockCert_of_checkZ 176400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_176650_176900 : rsB_blockCert factorialWeights 176650 176900.
Proof. exact (rsB_blockCert_of_checkZ 176650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_176900_177150 : rsB_blockCert factorialWeights 176900 177150.
Proof. exact (rsB_blockCert_of_checkZ 176900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_177150_177400 : rsB_blockCert factorialWeights 177150 177400.
Proof. exact (rsB_blockCert_of_checkZ 177150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_177400_177650 : rsB_blockCert factorialWeights 177400 177650.
Proof. exact (rsB_blockCert_of_checkZ 177400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_177650_177900 : rsB_blockCert factorialWeights 177650 177900.
Proof. exact (rsB_blockCert_of_checkZ 177650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_177900_178150 : rsB_blockCert factorialWeights 177900 178150.
Proof. exact (rsB_blockCert_of_checkZ 177900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_178150_178400 : rsB_blockCert factorialWeights 178150 178400.
Proof. exact (rsB_blockCert_of_checkZ 178150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_178400_178650 : rsB_blockCert factorialWeights 178400 178650.
Proof. exact (rsB_blockCert_of_checkZ 178400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_178650_178900 : rsB_blockCert factorialWeights 178650 178900.
Proof. exact (rsB_blockCert_of_checkZ 178650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_178900_179150 : rsB_blockCert factorialWeights 178900 179150.
Proof. exact (rsB_blockCert_of_checkZ 178900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_179150_179400 : rsB_blockCert factorialWeights 179150 179400.
Proof. exact (rsB_blockCert_of_checkZ 179150 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_179400_179650 : rsB_blockCert factorialWeights 179400 179650.
Proof. exact (rsB_blockCert_of_checkZ 179400 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_179650_179900 : rsB_blockCert factorialWeights 179650 179900.
Proof. exact (rsB_blockCert_of_checkZ 179650 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_179900_180150 : rsB_blockCert factorialWeights 179900 180150.
Proof. exact (rsB_blockCert_of_checkZ 179900 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_180150_180180 : rsB_blockCert factorialWeights 180150 180180.
Proof. exact (rsB_blockCert_of_checkZ 180150 30 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_join_150400_150900 : rsB_blockCert factorialWeights 150400 150900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_150400_150650 factorial_block_150650_150900). Qed.
Lemma factorial_join_150150_150900 : rsB_blockCert factorialWeights 150150 150900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_150150_150400 factorial_join_150400_150900). Qed.
Lemma factorial_join_150900_151400 : rsB_blockCert factorialWeights 150900 151400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_150900_151150 factorial_block_151150_151400). Qed.
Lemma factorial_join_151400_151900 : rsB_blockCert factorialWeights 151400 151900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_151400_151650 factorial_block_151650_151900). Qed.
Lemma factorial_join_150900_151900 : rsB_blockCert factorialWeights 150900 151900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150900_151400 factorial_join_151400_151900). Qed.
Lemma factorial_join_150150_151900 : rsB_blockCert factorialWeights 150150 151900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150150_150900 factorial_join_150900_151900). Qed.
Lemma factorial_join_151900_152400 : rsB_blockCert factorialWeights 151900 152400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_151900_152150 factorial_block_152150_152400). Qed.
Lemma factorial_join_152400_152900 : rsB_blockCert factorialWeights 152400 152900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_152400_152650 factorial_block_152650_152900). Qed.
Lemma factorial_join_151900_152900 : rsB_blockCert factorialWeights 151900 152900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_151900_152400 factorial_join_152400_152900). Qed.
Lemma factorial_join_152900_153400 : rsB_blockCert factorialWeights 152900 153400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_152900_153150 factorial_block_153150_153400). Qed.
Lemma factorial_join_153400_153900 : rsB_blockCert factorialWeights 153400 153900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_153400_153650 factorial_block_153650_153900). Qed.
Lemma factorial_join_152900_153900 : rsB_blockCert factorialWeights 152900 153900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_152900_153400 factorial_join_153400_153900). Qed.
Lemma factorial_join_151900_153900 : rsB_blockCert factorialWeights 151900 153900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_151900_152900 factorial_join_152900_153900). Qed.
Lemma factorial_join_150150_153900 : rsB_blockCert factorialWeights 150150 153900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150150_151900 factorial_join_151900_153900). Qed.
Lemma factorial_join_154150_154650 : rsB_blockCert factorialWeights 154150 154650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_154150_154400 factorial_block_154400_154650). Qed.
Lemma factorial_join_153900_154650 : rsB_blockCert factorialWeights 153900 154650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_153900_154150 factorial_join_154150_154650). Qed.
Lemma factorial_join_154650_155150 : rsB_blockCert factorialWeights 154650 155150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_154650_154900 factorial_block_154900_155150). Qed.
Lemma factorial_join_155150_155650 : rsB_blockCert factorialWeights 155150 155650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_155150_155400 factorial_block_155400_155650). Qed.
Lemma factorial_join_154650_155650 : rsB_blockCert factorialWeights 154650 155650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_154650_155150 factorial_join_155150_155650). Qed.
Lemma factorial_join_153900_155650 : rsB_blockCert factorialWeights 153900 155650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_153900_154650 factorial_join_154650_155650). Qed.
Lemma factorial_join_155650_156150 : rsB_blockCert factorialWeights 155650 156150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_155650_155900 factorial_block_155900_156150). Qed.
Lemma factorial_join_156150_156650 : rsB_blockCert factorialWeights 156150 156650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_156150_156400 factorial_block_156400_156650). Qed.
Lemma factorial_join_155650_156650 : rsB_blockCert factorialWeights 155650 156650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_155650_156150 factorial_join_156150_156650). Qed.
Lemma factorial_join_156650_157150 : rsB_blockCert factorialWeights 156650 157150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_156650_156900 factorial_block_156900_157150). Qed.
Lemma factorial_join_157150_157650 : rsB_blockCert factorialWeights 157150 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_157150_157400 factorial_block_157400_157650). Qed.
Lemma factorial_join_156650_157650 : rsB_blockCert factorialWeights 156650 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_156650_157150 factorial_join_157150_157650). Qed.
Lemma factorial_join_155650_157650 : rsB_blockCert factorialWeights 155650 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_155650_156650 factorial_join_156650_157650). Qed.
Lemma factorial_join_153900_157650 : rsB_blockCert factorialWeights 153900 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_153900_155650 factorial_join_155650_157650). Qed.
Lemma factorial_join_150150_157650 : rsB_blockCert factorialWeights 150150 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150150_153900 factorial_join_153900_157650). Qed.
Lemma factorial_join_157900_158400 : rsB_blockCert factorialWeights 157900 158400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_157900_158150 factorial_block_158150_158400). Qed.
Lemma factorial_join_157650_158400 : rsB_blockCert factorialWeights 157650 158400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_157650_157900 factorial_join_157900_158400). Qed.
Lemma factorial_join_158400_158900 : rsB_blockCert factorialWeights 158400 158900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_158400_158650 factorial_block_158650_158900). Qed.
Lemma factorial_join_158900_159400 : rsB_blockCert factorialWeights 158900 159400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_158900_159150 factorial_block_159150_159400). Qed.
Lemma factorial_join_158400_159400 : rsB_blockCert factorialWeights 158400 159400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_158400_158900 factorial_join_158900_159400). Qed.
Lemma factorial_join_157650_159400 : rsB_blockCert factorialWeights 157650 159400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_157650_158400 factorial_join_158400_159400). Qed.
Lemma factorial_join_159400_159900 : rsB_blockCert factorialWeights 159400 159900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_159400_159650 factorial_block_159650_159900). Qed.
Lemma factorial_join_159900_160400 : rsB_blockCert factorialWeights 159900 160400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_159900_160150 factorial_block_160150_160400). Qed.
Lemma factorial_join_159400_160400 : rsB_blockCert factorialWeights 159400 160400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_159400_159900 factorial_join_159900_160400). Qed.
Lemma factorial_join_160400_160900 : rsB_blockCert factorialWeights 160400 160900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_160400_160650 factorial_block_160650_160900). Qed.
Lemma factorial_join_160900_161400 : rsB_blockCert factorialWeights 160900 161400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_160900_161150 factorial_block_161150_161400). Qed.
Lemma factorial_join_160400_161400 : rsB_blockCert factorialWeights 160400 161400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_160400_160900 factorial_join_160900_161400). Qed.
Lemma factorial_join_159400_161400 : rsB_blockCert factorialWeights 159400 161400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_159400_160400 factorial_join_160400_161400). Qed.
Lemma factorial_join_157650_161400 : rsB_blockCert factorialWeights 157650 161400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_157650_159400 factorial_join_159400_161400). Qed.
Lemma factorial_join_161650_162150 : rsB_blockCert factorialWeights 161650 162150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_161650_161900 factorial_block_161900_162150). Qed.
Lemma factorial_join_161400_162150 : rsB_blockCert factorialWeights 161400 162150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_161400_161650 factorial_join_161650_162150). Qed.
Lemma factorial_join_162150_162650 : rsB_blockCert factorialWeights 162150 162650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_162150_162400 factorial_block_162400_162650). Qed.
Lemma factorial_join_162650_163150 : rsB_blockCert factorialWeights 162650 163150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_162650_162900 factorial_block_162900_163150). Qed.
Lemma factorial_join_162150_163150 : rsB_blockCert factorialWeights 162150 163150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_162150_162650 factorial_join_162650_163150). Qed.
Lemma factorial_join_161400_163150 : rsB_blockCert factorialWeights 161400 163150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_161400_162150 factorial_join_162150_163150). Qed.
Lemma factorial_join_163150_163650 : rsB_blockCert factorialWeights 163150 163650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_163150_163400 factorial_block_163400_163650). Qed.
Lemma factorial_join_163650_164150 : rsB_blockCert factorialWeights 163650 164150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_163650_163900 factorial_block_163900_164150). Qed.
Lemma factorial_join_163150_164150 : rsB_blockCert factorialWeights 163150 164150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_163150_163650 factorial_join_163650_164150). Qed.
Lemma factorial_join_164150_164650 : rsB_blockCert factorialWeights 164150 164650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_164150_164400 factorial_block_164400_164650). Qed.
Lemma factorial_join_164650_165150 : rsB_blockCert factorialWeights 164650 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_164650_164900 factorial_block_164900_165150). Qed.
Lemma factorial_join_164150_165150 : rsB_blockCert factorialWeights 164150 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_164150_164650 factorial_join_164650_165150). Qed.
Lemma factorial_join_163150_165150 : rsB_blockCert factorialWeights 163150 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_163150_164150 factorial_join_164150_165150). Qed.
Lemma factorial_join_161400_165150 : rsB_blockCert factorialWeights 161400 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_161400_163150 factorial_join_163150_165150). Qed.
Lemma factorial_join_157650_165150 : rsB_blockCert factorialWeights 157650 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_157650_161400 factorial_join_161400_165150). Qed.
Lemma factorial_join_150150_165150 : rsB_blockCert factorialWeights 150150 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150150_157650 factorial_join_157650_165150). Qed.
Lemma factorial_join_165400_165900 : rsB_blockCert factorialWeights 165400 165900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_165400_165650 factorial_block_165650_165900). Qed.
Lemma factorial_join_165150_165900 : rsB_blockCert factorialWeights 165150 165900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_165150_165400 factorial_join_165400_165900). Qed.
Lemma factorial_join_165900_166400 : rsB_blockCert factorialWeights 165900 166400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_165900_166150 factorial_block_166150_166400). Qed.
Lemma factorial_join_166400_166900 : rsB_blockCert factorialWeights 166400 166900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_166400_166650 factorial_block_166650_166900). Qed.
Lemma factorial_join_165900_166900 : rsB_blockCert factorialWeights 165900 166900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165900_166400 factorial_join_166400_166900). Qed.
Lemma factorial_join_165150_166900 : rsB_blockCert factorialWeights 165150 166900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165150_165900 factorial_join_165900_166900). Qed.
Lemma factorial_join_166900_167400 : rsB_blockCert factorialWeights 166900 167400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_166900_167150 factorial_block_167150_167400). Qed.
Lemma factorial_join_167400_167900 : rsB_blockCert factorialWeights 167400 167900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_167400_167650 factorial_block_167650_167900). Qed.
Lemma factorial_join_166900_167900 : rsB_blockCert factorialWeights 166900 167900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_166900_167400 factorial_join_167400_167900). Qed.
Lemma factorial_join_167900_168400 : rsB_blockCert factorialWeights 167900 168400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_167900_168150 factorial_block_168150_168400). Qed.
Lemma factorial_join_168400_168900 : rsB_blockCert factorialWeights 168400 168900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_168400_168650 factorial_block_168650_168900). Qed.
Lemma factorial_join_167900_168900 : rsB_blockCert factorialWeights 167900 168900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_167900_168400 factorial_join_168400_168900). Qed.
Lemma factorial_join_166900_168900 : rsB_blockCert factorialWeights 166900 168900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_166900_167900 factorial_join_167900_168900). Qed.
Lemma factorial_join_165150_168900 : rsB_blockCert factorialWeights 165150 168900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165150_166900 factorial_join_166900_168900). Qed.
Lemma factorial_join_169150_169650 : rsB_blockCert factorialWeights 169150 169650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_169150_169400 factorial_block_169400_169650). Qed.
Lemma factorial_join_168900_169650 : rsB_blockCert factorialWeights 168900 169650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_168900_169150 factorial_join_169150_169650). Qed.
Lemma factorial_join_169650_170150 : rsB_blockCert factorialWeights 169650 170150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_169650_169900 factorial_block_169900_170150). Qed.
Lemma factorial_join_170150_170650 : rsB_blockCert factorialWeights 170150 170650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_170150_170400 factorial_block_170400_170650). Qed.
Lemma factorial_join_169650_170650 : rsB_blockCert factorialWeights 169650 170650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_169650_170150 factorial_join_170150_170650). Qed.
Lemma factorial_join_168900_170650 : rsB_blockCert factorialWeights 168900 170650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_168900_169650 factorial_join_169650_170650). Qed.
Lemma factorial_join_170650_171150 : rsB_blockCert factorialWeights 170650 171150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_170650_170900 factorial_block_170900_171150). Qed.
Lemma factorial_join_171150_171650 : rsB_blockCert factorialWeights 171150 171650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_171150_171400 factorial_block_171400_171650). Qed.
Lemma factorial_join_170650_171650 : rsB_blockCert factorialWeights 170650 171650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_170650_171150 factorial_join_171150_171650). Qed.
Lemma factorial_join_171650_172150 : rsB_blockCert factorialWeights 171650 172150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_171650_171900 factorial_block_171900_172150). Qed.
Lemma factorial_join_172150_172650 : rsB_blockCert factorialWeights 172150 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_172150_172400 factorial_block_172400_172650). Qed.
Lemma factorial_join_171650_172650 : rsB_blockCert factorialWeights 171650 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_171650_172150 factorial_join_172150_172650). Qed.
Lemma factorial_join_170650_172650 : rsB_blockCert factorialWeights 170650 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_170650_171650 factorial_join_171650_172650). Qed.
Lemma factorial_join_168900_172650 : rsB_blockCert factorialWeights 168900 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_168900_170650 factorial_join_170650_172650). Qed.
Lemma factorial_join_165150_172650 : rsB_blockCert factorialWeights 165150 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165150_168900 factorial_join_168900_172650). Qed.
Lemma factorial_join_172900_173400 : rsB_blockCert factorialWeights 172900 173400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_172900_173150 factorial_block_173150_173400). Qed.
Lemma factorial_join_172650_173400 : rsB_blockCert factorialWeights 172650 173400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_172650_172900 factorial_join_172900_173400). Qed.
Lemma factorial_join_173400_173900 : rsB_blockCert factorialWeights 173400 173900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_173400_173650 factorial_block_173650_173900). Qed.
Lemma factorial_join_173900_174400 : rsB_blockCert factorialWeights 173900 174400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_173900_174150 factorial_block_174150_174400). Qed.
Lemma factorial_join_173400_174400 : rsB_blockCert factorialWeights 173400 174400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_173400_173900 factorial_join_173900_174400). Qed.
Lemma factorial_join_172650_174400 : rsB_blockCert factorialWeights 172650 174400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_172650_173400 factorial_join_173400_174400). Qed.
Lemma factorial_join_174400_174900 : rsB_blockCert factorialWeights 174400 174900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_174400_174650 factorial_block_174650_174900). Qed.
Lemma factorial_join_174900_175400 : rsB_blockCert factorialWeights 174900 175400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_174900_175150 factorial_block_175150_175400). Qed.
Lemma factorial_join_174400_175400 : rsB_blockCert factorialWeights 174400 175400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_174400_174900 factorial_join_174900_175400). Qed.
Lemma factorial_join_175400_175900 : rsB_blockCert factorialWeights 175400 175900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_175400_175650 factorial_block_175650_175900). Qed.
Lemma factorial_join_175900_176400 : rsB_blockCert factorialWeights 175900 176400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_175900_176150 factorial_block_176150_176400). Qed.
Lemma factorial_join_175400_176400 : rsB_blockCert factorialWeights 175400 176400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_175400_175900 factorial_join_175900_176400). Qed.
Lemma factorial_join_174400_176400 : rsB_blockCert factorialWeights 174400 176400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_174400_175400 factorial_join_175400_176400). Qed.
Lemma factorial_join_172650_176400 : rsB_blockCert factorialWeights 172650 176400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_172650_174400 factorial_join_174400_176400). Qed.
Lemma factorial_join_176400_176900 : rsB_blockCert factorialWeights 176400 176900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_176400_176650 factorial_block_176650_176900). Qed.
Lemma factorial_join_176900_177400 : rsB_blockCert factorialWeights 176900 177400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_176900_177150 factorial_block_177150_177400). Qed.
Lemma factorial_join_176400_177400 : rsB_blockCert factorialWeights 176400 177400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_176400_176900 factorial_join_176900_177400). Qed.
Lemma factorial_join_177400_177900 : rsB_blockCert factorialWeights 177400 177900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_177400_177650 factorial_block_177650_177900). Qed.
Lemma factorial_join_177900_178400 : rsB_blockCert factorialWeights 177900 178400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_177900_178150 factorial_block_178150_178400). Qed.
Lemma factorial_join_177400_178400 : rsB_blockCert factorialWeights 177400 178400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_177400_177900 factorial_join_177900_178400). Qed.
Lemma factorial_join_176400_178400 : rsB_blockCert factorialWeights 176400 178400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_176400_177400 factorial_join_177400_178400). Qed.
Lemma factorial_join_178400_178900 : rsB_blockCert factorialWeights 178400 178900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_178400_178650 factorial_block_178650_178900). Qed.
Lemma factorial_join_178900_179400 : rsB_blockCert factorialWeights 178900 179400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_178900_179150 factorial_block_179150_179400). Qed.
Lemma factorial_join_178400_179400 : rsB_blockCert factorialWeights 178400 179400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_178400_178900 factorial_join_178900_179400). Qed.
Lemma factorial_join_179400_179900 : rsB_blockCert factorialWeights 179400 179900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_179400_179650 factorial_block_179650_179900). Qed.
Lemma factorial_join_179900_180180 : rsB_blockCert factorialWeights 179900 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_179900_180150 factorial_block_180150_180180). Qed.
Lemma factorial_join_179400_180180 : rsB_blockCert factorialWeights 179400 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_179400_179900 factorial_join_179900_180180). Qed.
Lemma factorial_join_178400_180180 : rsB_blockCert factorialWeights 178400 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_178400_179400 factorial_join_179400_180180). Qed.
Lemma factorial_join_176400_180180 : rsB_blockCert factorialWeights 176400 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_176400_178400 factorial_join_178400_180180). Qed.
Lemma factorial_join_172650_180180 : rsB_blockCert factorialWeights 172650 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_172650_176400 factorial_join_176400_180180). Qed.
Lemma factorial_join_165150_180180 : rsB_blockCert factorialWeights 165150 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165150_172650 factorial_join_172650_180180). Qed.

(* Donor face (RosserSchoenfeld/RS12/FactorialData05.lean, line 2060,
   namespace RS12Factorial): the certificate table carries the block
   certificate on the interval from 150150 to 180180, the second of the
   three certificate shards of the period.  The statement is the block
   certificate rsB_blockCert of this leaf, the donor statement with its
   two orders and its bound carried by Set.  The proof is the donor
   proof: the join of the two halves of the shard. *)
Theorem factorial_certificate_05 : rsB_blockCert factorialWeights 150150 180180.
Proof.
  exact (floorBlock_join factorialWeights 150150 165150 180180
           factorial_join_150150_165150 factorial_join_165150_180180).
Qed.

(* The certificate shard of the donor (FactorialData11.lean, lines 13
   to 2062): the interval from 330330 to 360360 is tiled by 121 blocks,
   120 of 250 points and one of 30 points; 119 joins compose them, and
   the roster face is the last join.  Each block certificate is the
   soundness face of the checker at a kernel decision of the twin of
   the checker on the block; in the donor, factorial_block_a_b_check
   is the decision and factorial_block_a_b follows from it by
   checkFixedBlock_sound.  The names and the order are those of the
   donor file. *)
Lemma factorial_block_330330_330580 : rsB_blockCert factorialWeights 330330 330580.
Proof. exact (rsB_blockCert_of_checkZ 330330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_330580_330830 : rsB_blockCert factorialWeights 330580 330830.
Proof. exact (rsB_blockCert_of_checkZ 330580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_330830_331080 : rsB_blockCert factorialWeights 330830 331080.
Proof. exact (rsB_blockCert_of_checkZ 330830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_331080_331330 : rsB_blockCert factorialWeights 331080 331330.
Proof. exact (rsB_blockCert_of_checkZ 331080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_331330_331580 : rsB_blockCert factorialWeights 331330 331580.
Proof. exact (rsB_blockCert_of_checkZ 331330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_331580_331830 : rsB_blockCert factorialWeights 331580 331830.
Proof. exact (rsB_blockCert_of_checkZ 331580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_331830_332080 : rsB_blockCert factorialWeights 331830 332080.
Proof. exact (rsB_blockCert_of_checkZ 331830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_332080_332330 : rsB_blockCert factorialWeights 332080 332330.
Proof. exact (rsB_blockCert_of_checkZ 332080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_332330_332580 : rsB_blockCert factorialWeights 332330 332580.
Proof. exact (rsB_blockCert_of_checkZ 332330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_332580_332830 : rsB_blockCert factorialWeights 332580 332830.
Proof. exact (rsB_blockCert_of_checkZ 332580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_332830_333080 : rsB_blockCert factorialWeights 332830 333080.
Proof. exact (rsB_blockCert_of_checkZ 332830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_333080_333330 : rsB_blockCert factorialWeights 333080 333330.
Proof. exact (rsB_blockCert_of_checkZ 333080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_333330_333580 : rsB_blockCert factorialWeights 333330 333580.
Proof. exact (rsB_blockCert_of_checkZ 333330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_333580_333830 : rsB_blockCert factorialWeights 333580 333830.
Proof. exact (rsB_blockCert_of_checkZ 333580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_333830_334080 : rsB_blockCert factorialWeights 333830 334080.
Proof. exact (rsB_blockCert_of_checkZ 333830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_334080_334330 : rsB_blockCert factorialWeights 334080 334330.
Proof. exact (rsB_blockCert_of_checkZ 334080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_334330_334580 : rsB_blockCert factorialWeights 334330 334580.
Proof. exact (rsB_blockCert_of_checkZ 334330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_334580_334830 : rsB_blockCert factorialWeights 334580 334830.
Proof. exact (rsB_blockCert_of_checkZ 334580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_334830_335080 : rsB_blockCert factorialWeights 334830 335080.
Proof. exact (rsB_blockCert_of_checkZ 334830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_335080_335330 : rsB_blockCert factorialWeights 335080 335330.
Proof. exact (rsB_blockCert_of_checkZ 335080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_335330_335580 : rsB_blockCert factorialWeights 335330 335580.
Proof. exact (rsB_blockCert_of_checkZ 335330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_335580_335830 : rsB_blockCert factorialWeights 335580 335830.
Proof. exact (rsB_blockCert_of_checkZ 335580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_335830_336080 : rsB_blockCert factorialWeights 335830 336080.
Proof. exact (rsB_blockCert_of_checkZ 335830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_336080_336330 : rsB_blockCert factorialWeights 336080 336330.
Proof. exact (rsB_blockCert_of_checkZ 336080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_336330_336580 : rsB_blockCert factorialWeights 336330 336580.
Proof. exact (rsB_blockCert_of_checkZ 336330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_336580_336830 : rsB_blockCert factorialWeights 336580 336830.
Proof. exact (rsB_blockCert_of_checkZ 336580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_336830_337080 : rsB_blockCert factorialWeights 336830 337080.
Proof. exact (rsB_blockCert_of_checkZ 336830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_337080_337330 : rsB_blockCert factorialWeights 337080 337330.
Proof. exact (rsB_blockCert_of_checkZ 337080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_337330_337580 : rsB_blockCert factorialWeights 337330 337580.
Proof. exact (rsB_blockCert_of_checkZ 337330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_337580_337830 : rsB_blockCert factorialWeights 337580 337830.
Proof. exact (rsB_blockCert_of_checkZ 337580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_337830_338080 : rsB_blockCert factorialWeights 337830 338080.
Proof. exact (rsB_blockCert_of_checkZ 337830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_338080_338330 : rsB_blockCert factorialWeights 338080 338330.
Proof. exact (rsB_blockCert_of_checkZ 338080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_338330_338580 : rsB_blockCert factorialWeights 338330 338580.
Proof. exact (rsB_blockCert_of_checkZ 338330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_338580_338830 : rsB_blockCert factorialWeights 338580 338830.
Proof. exact (rsB_blockCert_of_checkZ 338580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_338830_339080 : rsB_blockCert factorialWeights 338830 339080.
Proof. exact (rsB_blockCert_of_checkZ 338830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_339080_339330 : rsB_blockCert factorialWeights 339080 339330.
Proof. exact (rsB_blockCert_of_checkZ 339080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_339330_339580 : rsB_blockCert factorialWeights 339330 339580.
Proof. exact (rsB_blockCert_of_checkZ 339330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_339580_339830 : rsB_blockCert factorialWeights 339580 339830.
Proof. exact (rsB_blockCert_of_checkZ 339580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_339830_340080 : rsB_blockCert factorialWeights 339830 340080.
Proof. exact (rsB_blockCert_of_checkZ 339830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_340080_340330 : rsB_blockCert factorialWeights 340080 340330.
Proof. exact (rsB_blockCert_of_checkZ 340080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_340330_340580 : rsB_blockCert factorialWeights 340330 340580.
Proof. exact (rsB_blockCert_of_checkZ 340330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_340580_340830 : rsB_blockCert factorialWeights 340580 340830.
Proof. exact (rsB_blockCert_of_checkZ 340580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_340830_341080 : rsB_blockCert factorialWeights 340830 341080.
Proof. exact (rsB_blockCert_of_checkZ 340830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_341080_341330 : rsB_blockCert factorialWeights 341080 341330.
Proof. exact (rsB_blockCert_of_checkZ 341080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_341330_341580 : rsB_blockCert factorialWeights 341330 341580.
Proof. exact (rsB_blockCert_of_checkZ 341330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_341580_341830 : rsB_blockCert factorialWeights 341580 341830.
Proof. exact (rsB_blockCert_of_checkZ 341580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_341830_342080 : rsB_blockCert factorialWeights 341830 342080.
Proof. exact (rsB_blockCert_of_checkZ 341830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_342080_342330 : rsB_blockCert factorialWeights 342080 342330.
Proof. exact (rsB_blockCert_of_checkZ 342080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_342330_342580 : rsB_blockCert factorialWeights 342330 342580.
Proof. exact (rsB_blockCert_of_checkZ 342330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_342580_342830 : rsB_blockCert factorialWeights 342580 342830.
Proof. exact (rsB_blockCert_of_checkZ 342580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_342830_343080 : rsB_blockCert factorialWeights 342830 343080.
Proof. exact (rsB_blockCert_of_checkZ 342830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_343080_343330 : rsB_blockCert factorialWeights 343080 343330.
Proof. exact (rsB_blockCert_of_checkZ 343080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_343330_343580 : rsB_blockCert factorialWeights 343330 343580.
Proof. exact (rsB_blockCert_of_checkZ 343330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_343580_343830 : rsB_blockCert factorialWeights 343580 343830.
Proof. exact (rsB_blockCert_of_checkZ 343580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_343830_344080 : rsB_blockCert factorialWeights 343830 344080.
Proof. exact (rsB_blockCert_of_checkZ 343830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_344080_344330 : rsB_blockCert factorialWeights 344080 344330.
Proof. exact (rsB_blockCert_of_checkZ 344080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_344330_344580 : rsB_blockCert factorialWeights 344330 344580.
Proof. exact (rsB_blockCert_of_checkZ 344330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_344580_344830 : rsB_blockCert factorialWeights 344580 344830.
Proof. exact (rsB_blockCert_of_checkZ 344580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_344830_345080 : rsB_blockCert factorialWeights 344830 345080.
Proof. exact (rsB_blockCert_of_checkZ 344830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_345080_345330 : rsB_blockCert factorialWeights 345080 345330.
Proof. exact (rsB_blockCert_of_checkZ 345080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_345330_345580 : rsB_blockCert factorialWeights 345330 345580.
Proof. exact (rsB_blockCert_of_checkZ 345330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_345580_345830 : rsB_blockCert factorialWeights 345580 345830.
Proof. exact (rsB_blockCert_of_checkZ 345580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_345830_346080 : rsB_blockCert factorialWeights 345830 346080.
Proof. exact (rsB_blockCert_of_checkZ 345830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_346080_346330 : rsB_blockCert factorialWeights 346080 346330.
Proof. exact (rsB_blockCert_of_checkZ 346080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_346330_346580 : rsB_blockCert factorialWeights 346330 346580.
Proof. exact (rsB_blockCert_of_checkZ 346330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_346580_346830 : rsB_blockCert factorialWeights 346580 346830.
Proof. exact (rsB_blockCert_of_checkZ 346580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_346830_347080 : rsB_blockCert factorialWeights 346830 347080.
Proof. exact (rsB_blockCert_of_checkZ 346830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_347080_347330 : rsB_blockCert factorialWeights 347080 347330.
Proof. exact (rsB_blockCert_of_checkZ 347080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_347330_347580 : rsB_blockCert factorialWeights 347330 347580.
Proof. exact (rsB_blockCert_of_checkZ 347330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_347580_347830 : rsB_blockCert factorialWeights 347580 347830.
Proof. exact (rsB_blockCert_of_checkZ 347580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_347830_348080 : rsB_blockCert factorialWeights 347830 348080.
Proof. exact (rsB_blockCert_of_checkZ 347830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_348080_348330 : rsB_blockCert factorialWeights 348080 348330.
Proof. exact (rsB_blockCert_of_checkZ 348080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_348330_348580 : rsB_blockCert factorialWeights 348330 348580.
Proof. exact (rsB_blockCert_of_checkZ 348330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_348580_348830 : rsB_blockCert factorialWeights 348580 348830.
Proof. exact (rsB_blockCert_of_checkZ 348580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_348830_349080 : rsB_blockCert factorialWeights 348830 349080.
Proof. exact (rsB_blockCert_of_checkZ 348830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_349080_349330 : rsB_blockCert factorialWeights 349080 349330.
Proof. exact (rsB_blockCert_of_checkZ 349080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_349330_349580 : rsB_blockCert factorialWeights 349330 349580.
Proof. exact (rsB_blockCert_of_checkZ 349330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_349580_349830 : rsB_blockCert factorialWeights 349580 349830.
Proof. exact (rsB_blockCert_of_checkZ 349580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_349830_350080 : rsB_blockCert factorialWeights 349830 350080.
Proof. exact (rsB_blockCert_of_checkZ 349830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_350080_350330 : rsB_blockCert factorialWeights 350080 350330.
Proof. exact (rsB_blockCert_of_checkZ 350080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_350330_350580 : rsB_blockCert factorialWeights 350330 350580.
Proof. exact (rsB_blockCert_of_checkZ 350330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_350580_350830 : rsB_blockCert factorialWeights 350580 350830.
Proof. exact (rsB_blockCert_of_checkZ 350580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_350830_351080 : rsB_blockCert factorialWeights 350830 351080.
Proof. exact (rsB_blockCert_of_checkZ 350830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_351080_351330 : rsB_blockCert factorialWeights 351080 351330.
Proof. exact (rsB_blockCert_of_checkZ 351080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_351330_351580 : rsB_blockCert factorialWeights 351330 351580.
Proof. exact (rsB_blockCert_of_checkZ 351330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_351580_351830 : rsB_blockCert factorialWeights 351580 351830.
Proof. exact (rsB_blockCert_of_checkZ 351580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_351830_352080 : rsB_blockCert factorialWeights 351830 352080.
Proof. exact (rsB_blockCert_of_checkZ 351830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_352080_352330 : rsB_blockCert factorialWeights 352080 352330.
Proof. exact (rsB_blockCert_of_checkZ 352080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_352330_352580 : rsB_blockCert factorialWeights 352330 352580.
Proof. exact (rsB_blockCert_of_checkZ 352330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_352580_352830 : rsB_blockCert factorialWeights 352580 352830.
Proof. exact (rsB_blockCert_of_checkZ 352580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_352830_353080 : rsB_blockCert factorialWeights 352830 353080.
Proof. exact (rsB_blockCert_of_checkZ 352830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_353080_353330 : rsB_blockCert factorialWeights 353080 353330.
Proof. exact (rsB_blockCert_of_checkZ 353080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_353330_353580 : rsB_blockCert factorialWeights 353330 353580.
Proof. exact (rsB_blockCert_of_checkZ 353330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_353580_353830 : rsB_blockCert factorialWeights 353580 353830.
Proof. exact (rsB_blockCert_of_checkZ 353580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_353830_354080 : rsB_blockCert factorialWeights 353830 354080.
Proof. exact (rsB_blockCert_of_checkZ 353830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_354080_354330 : rsB_blockCert factorialWeights 354080 354330.
Proof. exact (rsB_blockCert_of_checkZ 354080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_354330_354580 : rsB_blockCert factorialWeights 354330 354580.
Proof. exact (rsB_blockCert_of_checkZ 354330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_354580_354830 : rsB_blockCert factorialWeights 354580 354830.
Proof. exact (rsB_blockCert_of_checkZ 354580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_354830_355080 : rsB_blockCert factorialWeights 354830 355080.
Proof. exact (rsB_blockCert_of_checkZ 354830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_355080_355330 : rsB_blockCert factorialWeights 355080 355330.
Proof. exact (rsB_blockCert_of_checkZ 355080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_355330_355580 : rsB_blockCert factorialWeights 355330 355580.
Proof. exact (rsB_blockCert_of_checkZ 355330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_355580_355830 : rsB_blockCert factorialWeights 355580 355830.
Proof. exact (rsB_blockCert_of_checkZ 355580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_355830_356080 : rsB_blockCert factorialWeights 355830 356080.
Proof. exact (rsB_blockCert_of_checkZ 355830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_356080_356330 : rsB_blockCert factorialWeights 356080 356330.
Proof. exact (rsB_blockCert_of_checkZ 356080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_356330_356580 : rsB_blockCert factorialWeights 356330 356580.
Proof. exact (rsB_blockCert_of_checkZ 356330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_356580_356830 : rsB_blockCert factorialWeights 356580 356830.
Proof. exact (rsB_blockCert_of_checkZ 356580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_356830_357080 : rsB_blockCert factorialWeights 356830 357080.
Proof. exact (rsB_blockCert_of_checkZ 356830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_357080_357330 : rsB_blockCert factorialWeights 357080 357330.
Proof. exact (rsB_blockCert_of_checkZ 357080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_357330_357580 : rsB_blockCert factorialWeights 357330 357580.
Proof. exact (rsB_blockCert_of_checkZ 357330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_357580_357830 : rsB_blockCert factorialWeights 357580 357830.
Proof. exact (rsB_blockCert_of_checkZ 357580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_357830_358080 : rsB_blockCert factorialWeights 357830 358080.
Proof. exact (rsB_blockCert_of_checkZ 357830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_358080_358330 : rsB_blockCert factorialWeights 358080 358330.
Proof. exact (rsB_blockCert_of_checkZ 358080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_358330_358580 : rsB_blockCert factorialWeights 358330 358580.
Proof. exact (rsB_blockCert_of_checkZ 358330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_358580_358830 : rsB_blockCert factorialWeights 358580 358830.
Proof. exact (rsB_blockCert_of_checkZ 358580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_358830_359080 : rsB_blockCert factorialWeights 358830 359080.
Proof. exact (rsB_blockCert_of_checkZ 358830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_359080_359330 : rsB_blockCert factorialWeights 359080 359330.
Proof. exact (rsB_blockCert_of_checkZ 359080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_359330_359580 : rsB_blockCert factorialWeights 359330 359580.
Proof. exact (rsB_blockCert_of_checkZ 359330 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_359580_359830 : rsB_blockCert factorialWeights 359580 359830.
Proof. exact (rsB_blockCert_of_checkZ 359580 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_359830_360080 : rsB_blockCert factorialWeights 359830 360080.
Proof. exact (rsB_blockCert_of_checkZ 359830 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_360080_360330 : rsB_blockCert factorialWeights 360080 360330.
Proof. exact (rsB_blockCert_of_checkZ 360080 250 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_block_360330_360360 : rsB_blockCert factorialWeights 360330 360360.
Proof. exact (rsB_blockCert_of_checkZ 360330 30 ltac:(vm_compute; reflexivity)). Qed.

Lemma factorial_join_330580_331080 : rsB_blockCert factorialWeights 330580 331080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_330580_330830 factorial_block_330830_331080). Qed.
Lemma factorial_join_330330_331080 : rsB_blockCert factorialWeights 330330 331080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_330330_330580 factorial_join_330580_331080). Qed.
Lemma factorial_join_331080_331580 : rsB_blockCert factorialWeights 331080 331580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_331080_331330 factorial_block_331330_331580). Qed.
Lemma factorial_join_331580_332080 : rsB_blockCert factorialWeights 331580 332080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_331580_331830 factorial_block_331830_332080). Qed.
Lemma factorial_join_331080_332080 : rsB_blockCert factorialWeights 331080 332080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_331080_331580 factorial_join_331580_332080). Qed.
Lemma factorial_join_330330_332080 : rsB_blockCert factorialWeights 330330 332080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_330330_331080 factorial_join_331080_332080). Qed.
Lemma factorial_join_332080_332580 : rsB_blockCert factorialWeights 332080 332580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_332080_332330 factorial_block_332330_332580). Qed.
Lemma factorial_join_332580_333080 : rsB_blockCert factorialWeights 332580 333080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_332580_332830 factorial_block_332830_333080). Qed.
Lemma factorial_join_332080_333080 : rsB_blockCert factorialWeights 332080 333080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_332080_332580 factorial_join_332580_333080). Qed.
Lemma factorial_join_333080_333580 : rsB_blockCert factorialWeights 333080 333580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_333080_333330 factorial_block_333330_333580). Qed.
Lemma factorial_join_333580_334080 : rsB_blockCert factorialWeights 333580 334080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_333580_333830 factorial_block_333830_334080). Qed.
Lemma factorial_join_333080_334080 : rsB_blockCert factorialWeights 333080 334080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_333080_333580 factorial_join_333580_334080). Qed.
Lemma factorial_join_332080_334080 : rsB_blockCert factorialWeights 332080 334080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_332080_333080 factorial_join_333080_334080). Qed.
Lemma factorial_join_330330_334080 : rsB_blockCert factorialWeights 330330 334080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_330330_332080 factorial_join_332080_334080). Qed.
Lemma factorial_join_334330_334830 : rsB_blockCert factorialWeights 334330 334830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_334330_334580 factorial_block_334580_334830). Qed.
Lemma factorial_join_334080_334830 : rsB_blockCert factorialWeights 334080 334830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_334080_334330 factorial_join_334330_334830). Qed.
Lemma factorial_join_334830_335330 : rsB_blockCert factorialWeights 334830 335330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_334830_335080 factorial_block_335080_335330). Qed.
Lemma factorial_join_335330_335830 : rsB_blockCert factorialWeights 335330 335830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_335330_335580 factorial_block_335580_335830). Qed.
Lemma factorial_join_334830_335830 : rsB_blockCert factorialWeights 334830 335830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_334830_335330 factorial_join_335330_335830). Qed.
Lemma factorial_join_334080_335830 : rsB_blockCert factorialWeights 334080 335830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_334080_334830 factorial_join_334830_335830). Qed.
Lemma factorial_join_335830_336330 : rsB_blockCert factorialWeights 335830 336330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_335830_336080 factorial_block_336080_336330). Qed.
Lemma factorial_join_336330_336830 : rsB_blockCert factorialWeights 336330 336830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_336330_336580 factorial_block_336580_336830). Qed.
Lemma factorial_join_335830_336830 : rsB_blockCert factorialWeights 335830 336830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_335830_336330 factorial_join_336330_336830). Qed.
Lemma factorial_join_336830_337330 : rsB_blockCert factorialWeights 336830 337330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_336830_337080 factorial_block_337080_337330). Qed.
Lemma factorial_join_337330_337830 : rsB_blockCert factorialWeights 337330 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_337330_337580 factorial_block_337580_337830). Qed.
Lemma factorial_join_336830_337830 : rsB_blockCert factorialWeights 336830 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_336830_337330 factorial_join_337330_337830). Qed.
Lemma factorial_join_335830_337830 : rsB_blockCert factorialWeights 335830 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_335830_336830 factorial_join_336830_337830). Qed.
Lemma factorial_join_334080_337830 : rsB_blockCert factorialWeights 334080 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_334080_335830 factorial_join_335830_337830). Qed.
Lemma factorial_join_330330_337830 : rsB_blockCert factorialWeights 330330 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_330330_334080 factorial_join_334080_337830). Qed.
Lemma factorial_join_338080_338580 : rsB_blockCert factorialWeights 338080 338580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_338080_338330 factorial_block_338330_338580). Qed.
Lemma factorial_join_337830_338580 : rsB_blockCert factorialWeights 337830 338580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_337830_338080 factorial_join_338080_338580). Qed.
Lemma factorial_join_338580_339080 : rsB_blockCert factorialWeights 338580 339080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_338580_338830 factorial_block_338830_339080). Qed.
Lemma factorial_join_339080_339580 : rsB_blockCert factorialWeights 339080 339580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_339080_339330 factorial_block_339330_339580). Qed.
Lemma factorial_join_338580_339580 : rsB_blockCert factorialWeights 338580 339580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_338580_339080 factorial_join_339080_339580). Qed.
Lemma factorial_join_337830_339580 : rsB_blockCert factorialWeights 337830 339580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_337830_338580 factorial_join_338580_339580). Qed.
Lemma factorial_join_339580_340080 : rsB_blockCert factorialWeights 339580 340080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_339580_339830 factorial_block_339830_340080). Qed.
Lemma factorial_join_340080_340580 : rsB_blockCert factorialWeights 340080 340580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_340080_340330 factorial_block_340330_340580). Qed.
Lemma factorial_join_339580_340580 : rsB_blockCert factorialWeights 339580 340580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_339580_340080 factorial_join_340080_340580). Qed.
Lemma factorial_join_340580_341080 : rsB_blockCert factorialWeights 340580 341080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_340580_340830 factorial_block_340830_341080). Qed.
Lemma factorial_join_341080_341580 : rsB_blockCert factorialWeights 341080 341580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_341080_341330 factorial_block_341330_341580). Qed.
Lemma factorial_join_340580_341580 : rsB_blockCert factorialWeights 340580 341580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_340580_341080 factorial_join_341080_341580). Qed.
Lemma factorial_join_339580_341580 : rsB_blockCert factorialWeights 339580 341580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_339580_340580 factorial_join_340580_341580). Qed.
Lemma factorial_join_337830_341580 : rsB_blockCert factorialWeights 337830 341580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_337830_339580 factorial_join_339580_341580). Qed.
Lemma factorial_join_341830_342330 : rsB_blockCert factorialWeights 341830 342330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_341830_342080 factorial_block_342080_342330). Qed.
Lemma factorial_join_341580_342330 : rsB_blockCert factorialWeights 341580 342330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_341580_341830 factorial_join_341830_342330). Qed.
Lemma factorial_join_342330_342830 : rsB_blockCert factorialWeights 342330 342830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_342330_342580 factorial_block_342580_342830). Qed.
Lemma factorial_join_342830_343330 : rsB_blockCert factorialWeights 342830 343330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_342830_343080 factorial_block_343080_343330). Qed.
Lemma factorial_join_342330_343330 : rsB_blockCert factorialWeights 342330 343330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_342330_342830 factorial_join_342830_343330). Qed.
Lemma factorial_join_341580_343330 : rsB_blockCert factorialWeights 341580 343330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_341580_342330 factorial_join_342330_343330). Qed.
Lemma factorial_join_343330_343830 : rsB_blockCert factorialWeights 343330 343830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_343330_343580 factorial_block_343580_343830). Qed.
Lemma factorial_join_343830_344330 : rsB_blockCert factorialWeights 343830 344330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_343830_344080 factorial_block_344080_344330). Qed.
Lemma factorial_join_343330_344330 : rsB_blockCert factorialWeights 343330 344330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_343330_343830 factorial_join_343830_344330). Qed.
Lemma factorial_join_344330_344830 : rsB_blockCert factorialWeights 344330 344830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_344330_344580 factorial_block_344580_344830). Qed.
Lemma factorial_join_344830_345330 : rsB_blockCert factorialWeights 344830 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_344830_345080 factorial_block_345080_345330). Qed.
Lemma factorial_join_344330_345330 : rsB_blockCert factorialWeights 344330 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_344330_344830 factorial_join_344830_345330). Qed.
Lemma factorial_join_343330_345330 : rsB_blockCert factorialWeights 343330 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_343330_344330 factorial_join_344330_345330). Qed.
Lemma factorial_join_341580_345330 : rsB_blockCert factorialWeights 341580 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_341580_343330 factorial_join_343330_345330). Qed.
Lemma factorial_join_337830_345330 : rsB_blockCert factorialWeights 337830 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_337830_341580 factorial_join_341580_345330). Qed.
Lemma factorial_join_330330_345330 : rsB_blockCert factorialWeights 330330 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_330330_337830 factorial_join_337830_345330). Qed.
Lemma factorial_join_345580_346080 : rsB_blockCert factorialWeights 345580 346080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_345580_345830 factorial_block_345830_346080). Qed.
Lemma factorial_join_345330_346080 : rsB_blockCert factorialWeights 345330 346080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_345330_345580 factorial_join_345580_346080). Qed.
Lemma factorial_join_346080_346580 : rsB_blockCert factorialWeights 346080 346580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_346080_346330 factorial_block_346330_346580). Qed.
Lemma factorial_join_346580_347080 : rsB_blockCert factorialWeights 346580 347080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_346580_346830 factorial_block_346830_347080). Qed.
Lemma factorial_join_346080_347080 : rsB_blockCert factorialWeights 346080 347080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_346080_346580 factorial_join_346580_347080). Qed.
Lemma factorial_join_345330_347080 : rsB_blockCert factorialWeights 345330 347080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_345330_346080 factorial_join_346080_347080). Qed.
Lemma factorial_join_347080_347580 : rsB_blockCert factorialWeights 347080 347580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_347080_347330 factorial_block_347330_347580). Qed.
Lemma factorial_join_347580_348080 : rsB_blockCert factorialWeights 347580 348080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_347580_347830 factorial_block_347830_348080). Qed.
Lemma factorial_join_347080_348080 : rsB_blockCert factorialWeights 347080 348080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_347080_347580 factorial_join_347580_348080). Qed.
Lemma factorial_join_348080_348580 : rsB_blockCert factorialWeights 348080 348580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_348080_348330 factorial_block_348330_348580). Qed.
Lemma factorial_join_348580_349080 : rsB_blockCert factorialWeights 348580 349080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_348580_348830 factorial_block_348830_349080). Qed.
Lemma factorial_join_348080_349080 : rsB_blockCert factorialWeights 348080 349080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_348080_348580 factorial_join_348580_349080). Qed.
Lemma factorial_join_347080_349080 : rsB_blockCert factorialWeights 347080 349080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_347080_348080 factorial_join_348080_349080). Qed.
Lemma factorial_join_345330_349080 : rsB_blockCert factorialWeights 345330 349080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_345330_347080 factorial_join_347080_349080). Qed.
Lemma factorial_join_349330_349830 : rsB_blockCert factorialWeights 349330 349830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_349330_349580 factorial_block_349580_349830). Qed.
Lemma factorial_join_349080_349830 : rsB_blockCert factorialWeights 349080 349830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_349080_349330 factorial_join_349330_349830). Qed.
Lemma factorial_join_349830_350330 : rsB_blockCert factorialWeights 349830 350330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_349830_350080 factorial_block_350080_350330). Qed.
Lemma factorial_join_350330_350830 : rsB_blockCert factorialWeights 350330 350830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_350330_350580 factorial_block_350580_350830). Qed.
Lemma factorial_join_349830_350830 : rsB_blockCert factorialWeights 349830 350830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_349830_350330 factorial_join_350330_350830). Qed.
Lemma factorial_join_349080_350830 : rsB_blockCert factorialWeights 349080 350830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_349080_349830 factorial_join_349830_350830). Qed.
Lemma factorial_join_350830_351330 : rsB_blockCert factorialWeights 350830 351330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_350830_351080 factorial_block_351080_351330). Qed.
Lemma factorial_join_351330_351830 : rsB_blockCert factorialWeights 351330 351830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_351330_351580 factorial_block_351580_351830). Qed.
Lemma factorial_join_350830_351830 : rsB_blockCert factorialWeights 350830 351830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_350830_351330 factorial_join_351330_351830). Qed.
Lemma factorial_join_351830_352330 : rsB_blockCert factorialWeights 351830 352330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_351830_352080 factorial_block_352080_352330). Qed.
Lemma factorial_join_352330_352830 : rsB_blockCert factorialWeights 352330 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_352330_352580 factorial_block_352580_352830). Qed.
Lemma factorial_join_351830_352830 : rsB_blockCert factorialWeights 351830 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_351830_352330 factorial_join_352330_352830). Qed.
Lemma factorial_join_350830_352830 : rsB_blockCert factorialWeights 350830 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_350830_351830 factorial_join_351830_352830). Qed.
Lemma factorial_join_349080_352830 : rsB_blockCert factorialWeights 349080 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_349080_350830 factorial_join_350830_352830). Qed.
Lemma factorial_join_345330_352830 : rsB_blockCert factorialWeights 345330 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_345330_349080 factorial_join_349080_352830). Qed.
Lemma factorial_join_353080_353580 : rsB_blockCert factorialWeights 353080 353580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_353080_353330 factorial_block_353330_353580). Qed.
Lemma factorial_join_352830_353580 : rsB_blockCert factorialWeights 352830 353580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_352830_353080 factorial_join_353080_353580). Qed.
Lemma factorial_join_353580_354080 : rsB_blockCert factorialWeights 353580 354080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_353580_353830 factorial_block_353830_354080). Qed.
Lemma factorial_join_354080_354580 : rsB_blockCert factorialWeights 354080 354580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_354080_354330 factorial_block_354330_354580). Qed.
Lemma factorial_join_353580_354580 : rsB_blockCert factorialWeights 353580 354580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_353580_354080 factorial_join_354080_354580). Qed.
Lemma factorial_join_352830_354580 : rsB_blockCert factorialWeights 352830 354580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_352830_353580 factorial_join_353580_354580). Qed.
Lemma factorial_join_354580_355080 : rsB_blockCert factorialWeights 354580 355080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_354580_354830 factorial_block_354830_355080). Qed.
Lemma factorial_join_355080_355580 : rsB_blockCert factorialWeights 355080 355580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_355080_355330 factorial_block_355330_355580). Qed.
Lemma factorial_join_354580_355580 : rsB_blockCert factorialWeights 354580 355580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_354580_355080 factorial_join_355080_355580). Qed.
Lemma factorial_join_355580_356080 : rsB_blockCert factorialWeights 355580 356080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_355580_355830 factorial_block_355830_356080). Qed.
Lemma factorial_join_356080_356580 : rsB_blockCert factorialWeights 356080 356580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_356080_356330 factorial_block_356330_356580). Qed.
Lemma factorial_join_355580_356580 : rsB_blockCert factorialWeights 355580 356580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_355580_356080 factorial_join_356080_356580). Qed.
Lemma factorial_join_354580_356580 : rsB_blockCert factorialWeights 354580 356580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_354580_355580 factorial_join_355580_356580). Qed.
Lemma factorial_join_352830_356580 : rsB_blockCert factorialWeights 352830 356580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_352830_354580 factorial_join_354580_356580). Qed.
Lemma factorial_join_356580_357080 : rsB_blockCert factorialWeights 356580 357080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_356580_356830 factorial_block_356830_357080). Qed.
Lemma factorial_join_357080_357580 : rsB_blockCert factorialWeights 357080 357580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_357080_357330 factorial_block_357330_357580). Qed.
Lemma factorial_join_356580_357580 : rsB_blockCert factorialWeights 356580 357580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_356580_357080 factorial_join_357080_357580). Qed.
Lemma factorial_join_357580_358080 : rsB_blockCert factorialWeights 357580 358080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_357580_357830 factorial_block_357830_358080). Qed.
Lemma factorial_join_358080_358580 : rsB_blockCert factorialWeights 358080 358580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_358080_358330 factorial_block_358330_358580). Qed.
Lemma factorial_join_357580_358580 : rsB_blockCert factorialWeights 357580 358580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_357580_358080 factorial_join_358080_358580). Qed.
Lemma factorial_join_356580_358580 : rsB_blockCert factorialWeights 356580 358580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_356580_357580 factorial_join_357580_358580). Qed.
Lemma factorial_join_358580_359080 : rsB_blockCert factorialWeights 358580 359080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_358580_358830 factorial_block_358830_359080). Qed.
Lemma factorial_join_359080_359580 : rsB_blockCert factorialWeights 359080 359580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_359080_359330 factorial_block_359330_359580). Qed.
Lemma factorial_join_358580_359580 : rsB_blockCert factorialWeights 358580 359580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_358580_359080 factorial_join_359080_359580). Qed.
Lemma factorial_join_359580_360080 : rsB_blockCert factorialWeights 359580 360080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_359580_359830 factorial_block_359830_360080). Qed.
Lemma factorial_join_360080_360360 : rsB_blockCert factorialWeights 360080 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_360080_360330 factorial_block_360330_360360). Qed.
Lemma factorial_join_359580_360360 : rsB_blockCert factorialWeights 359580 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_359580_360080 factorial_join_360080_360360). Qed.
Lemma factorial_join_358580_360360 : rsB_blockCert factorialWeights 358580 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_358580_359580 factorial_join_359580_360360). Qed.
Lemma factorial_join_356580_360360 : rsB_blockCert factorialWeights 356580 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_356580_358580 factorial_join_358580_360360). Qed.
Lemma factorial_join_352830_360360 : rsB_blockCert factorialWeights 352830 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_352830_356580 factorial_join_356580_360360). Qed.
Lemma factorial_join_345330_360360 : rsB_blockCert factorialWeights 345330 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_345330_352830 factorial_join_352830_360360). Qed.

(* Donor face (RosserSchoenfeld/RS12/FactorialData11.lean, line 2060,
   namespace RS12Factorial): the certificate table carries the block
   certificate on the interval from 330330 to 360360, the third of the
   three certificate shards of the period.  The statement is the block
   certificate rsB_blockCert of this leaf, the donor statement with its
   two orders and its bound carried by Set.  The proof is the donor
   proof: the join of the two halves of the shard. *)
Theorem factorial_certificate_11 : rsB_blockCert factorialWeights 330330 360360.
Proof.
  exact (floorBlock_join factorialWeights 330330 345330 360360
           factorial_join_330330_345330 factorial_join_345330_360360).
Qed.

(* The period join of the donor (FactorialData.lean, lines 28 to 80):
   the twelve certificate shards of the period are 30030-point
   certificates.  The three shards carried by the donor files
   FactorialData00, FactorialData05 and FactorialData11 are the roster
   faces above; the nine further shards are decided here, each by one
   kernel decision of the twin of the checker over its 30030 points.
   The eleven joins compose the twelve shards along the donor tree,
   and the roster face factorial_join_0_360360 is its root. *)
Lemma factorial_certificate_01 : rsB_blockCert factorialWeights 30030 60060.
Proof. exact (rsB_blockCert_of_checkZ 30030 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_02 : rsB_blockCert factorialWeights 60060 90090.
Proof. exact (rsB_blockCert_of_checkZ 60060 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_03 : rsB_blockCert factorialWeights 90090 120120.
Proof. exact (rsB_blockCert_of_checkZ 90090 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_04 : rsB_blockCert factorialWeights 120120 150150.
Proof. exact (rsB_blockCert_of_checkZ 120120 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_06 : rsB_blockCert factorialWeights 180180 210210.
Proof. exact (rsB_blockCert_of_checkZ 180180 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_07 : rsB_blockCert factorialWeights 210210 240240.
Proof. exact (rsB_blockCert_of_checkZ 210210 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_08 : rsB_blockCert factorialWeights 240240 270270.
Proof. exact (rsB_blockCert_of_checkZ 240240 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_09 : rsB_blockCert factorialWeights 270270 300300.
Proof. exact (rsB_blockCert_of_checkZ 270270 30030 ltac:(vm_compute; reflexivity)). Qed.
Lemma factorial_certificate_10 : rsB_blockCert factorialWeights 300300 330330.
Proof. exact (rsB_blockCert_of_checkZ 300300 30030 ltac:(vm_compute; reflexivity)). Qed.

Lemma factorial_join_30030_90090 : rsB_blockCert factorialWeights 30030 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_01 factorial_certificate_02). Qed.
Lemma factorial_join_0_90090 : rsB_blockCert factorialWeights 0 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_00 factorial_join_30030_90090). Qed.
Lemma factorial_join_120120_180180 : rsB_blockCert factorialWeights 120120 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_04 factorial_certificate_05). Qed.
Lemma factorial_join_90090_180180 : rsB_blockCert factorialWeights 90090 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_03 factorial_join_120120_180180). Qed.
Lemma factorial_join_0_180180 : rsB_blockCert factorialWeights 0 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_90090 factorial_join_90090_180180). Qed.
Lemma factorial_join_210210_270270 : rsB_blockCert factorialWeights 210210 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_07 factorial_certificate_08). Qed.
Lemma factorial_join_180180_270270 : rsB_blockCert factorialWeights 180180 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_06 factorial_join_210210_270270). Qed.
Lemma factorial_join_300300_360360 : rsB_blockCert factorialWeights 300300 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_10 factorial_certificate_11). Qed.
Lemma factorial_join_270270_360360 : rsB_blockCert factorialWeights 270270 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_09 factorial_join_300300_360360). Qed.
Lemma factorial_join_180180_360360 : rsB_blockCert factorialWeights 180180 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_180180_270270 factorial_join_270270_360360). Qed.

(* Donor face (RosserSchoenfeld/RS12/FactorialData.lean, line 78,
   namespace RS12Factorial): the certificate table carries the block
   certificate on the whole period, from 0 to 360360.  The statement
   is the block certificate rsB_blockCert of this leaf, the donor
   statement with its two orders and its bound carried by Set.  The
   proof is the donor proof: the root of the join tree over the
   twelve certificate shards, the left half of the period from the
   shards 0 to 5 and the right half from the shards 6 to 11. *)
Theorem factorial_join_0_360360 : rsB_blockCert factorialWeights 0 360360.
Proof.
  exact (floorBlock_join factorialWeights 0 180180 360360
           factorial_join_0_180180 factorial_join_180180_360360).
Qed.
