(* ===================================================================== *)
(* File        : cwb_rs_induct_carriers.v                                *)
(* Mission. Set-carried truth carriers and the bracket bridges: the     *)
(*   identity inductive rsiId, the boolean/nat/Z decision carriers      *)
(*   (zzBoolT, zzNatEqT, zzNatLeT, zzZEqT, zzZLeT), the Set-carried     *)
(*   rational order rsiQleT and the eight bridge lemmas between them    *)
(*   (rsi_id_eq_true, rsi_boolT_of, rsi_qleT_of, rsi_qleT_imp_le,       *)
(*   rsiQleT_of, rsiQleT_imp_le, rsi_le_imp_qleT). Head of the leaf     *)
(*   DAG.                                                               *)
(* Source. Lines 15-82 of the retired monolith cwb_rs_induct.v          *)
(*   (966 lines, 94 statement openers), split into seven leaves;        *)
(*   statement faces migrate verbatim.                                  *)
(* Dependencies. Stdlib List, PeanoNat, Lia, QArith.QArith, ZArith,     *)
(*   Lqa. No leaf dependencies.                                         *)
(* Constructivity. Pure constructive Set carriers over nat, Z, Q, bool;  *)
(*   no Reals and no classical imports; kernel-closed (Print            *)
(*   Assumptions clean); coqc 9.3.0 rc=0, vo magic 436f7121 000160bc,   *)
(*   .vo newer than source; registered in order.txt.                    *)
(* Custodian. wall9 landing line.                                       *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the             *)
(*   -Q tree mapping; rc=0 gate, vo magic 436f7121 000160bc,         *)
(*   .vo newer than source (comment-only edits since build).         *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ==================== Section 0. Set-carried carriers ==================== *)

(* Set-carried truth carriers, in the main tree convention: the boolean
   test decides the branch, and an inhabitant exists exactly when the
   test came out in the truth branch.  zzNatEqT and zzNatLeT follow the
   piu_zz_constants convention as used by the sandbox leaf cwb_psi_def;
   zzBoolT is the plain boolean carrier used by the kernel decision
   faces. *)

Inductive rsiId {A : Set} (x : A) : A -> Set :=
| rsiId_refl : rsiId x x.

Arguments rsiId_refl {A} {x}.

Definition zzBoolT (b : bool) : Set :=
  match b with true => unit | false => Empty_set end.

Definition zzNatEqT (n m : nat) : Set :=
  match Nat.eqb n m with true => unit | false => Empty_set end.

Definition zzNatLeT (n m : nat) : Set :=
  match Nat.leb n m with true => unit | false => Empty_set end.

(* The binary-integer twins.  Coq's nat is unary, so the donor's block
   checker, whose Lean nat carrier is a binary machine integer, is
   carried here on the binary Z of the stdlib: the marching accumulator
   and the eight-power logarithm units stay kernel-computable at the
   fixed inputs, while the point values themselves stay on nat. *)
Definition zzZEqT (a b : Z) : Set :=
  match Z.eqb a b with true => unit | false => Empty_set end.

Definition zzZLeT (a b : Z) : Set :=
  match Z.leb a b with true => unit | false => Empty_set end.

(* Set-carried rational order, in the S02_CauchyComplete tree convention:
   the decidable Q comparison pinned to its truth value by the
   Set-carried identity. *)
Definition rsiQleT (x y : Q) : Set := rsiId (Qle_bool x y) true.

Lemma rsi_id_eq_true : forall b : bool, rsiId b true -> b = true.
Proof. intros b H. inversion H. reflexivity. Qed.

Lemma rsi_boolT_of : forall b : bool, b = true -> zzBoolT b.
Proof. intros b H. rewrite H. exact tt. Qed.

Lemma rsi_qleT_of : forall x y : Q, Qle_bool x y = true -> rsiQleT x y.
Proof. intros x y H. unfold rsiQleT. rewrite H. apply rsiId_refl. Qed.

Lemma rsi_qleT_imp_le : forall x y : Q, rsiQleT x y -> (x <= y)%Q.
Proof.
  intros x y H. apply (proj1 (Qle_bool_iff x y)).
  exact (rsi_id_eq_true _ H).
Qed.

(* Aliases of the two bracket bridges under the camel-case naming
   convention, so consumers of either naming convention reach the same
   two faces. *)
Lemma rsiQleT_of : forall x y : Q, Qle_bool x y = true -> rsiQleT x y.
Proof. exact rsi_qleT_of. Qed.

Lemma rsiQleT_imp_le : forall x y : Q, rsiQleT x y -> (x <= y)%Q.
Proof. exact rsi_qleT_imp_le. Qed.

Lemma rsi_le_imp_qleT : forall x y : Q, (x <= y)%Q -> rsiQleT x y.
Proof.
  intros x y H. apply rsi_qleT_of.
  exact (proj2 (Qle_bool_iff x y) H).
Qed.
