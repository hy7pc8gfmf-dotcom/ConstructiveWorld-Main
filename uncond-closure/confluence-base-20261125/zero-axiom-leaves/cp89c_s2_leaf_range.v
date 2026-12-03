(* ===================================================================== *)
(* File name: cp89c_s2_leaf_range.v                                      *)
(* Mission: the range of the periodic machine over one period and for    *)
(*   every argument.  The range test of one point is a boolean; one      *)
(*   computational lemma scans the period, and the general bound         *)
(*   follows from it and from the period.                                *)
(* Statement inventory: cp89_F_in_range (Definition);                    *)
(*   cp89_F_in_range_spec, cp89_F_range_window, cp89_F_bounds (Lemmas);   *)
(*   cp89_F_window_ok_true (Lemma, closed by vm_compute).                *)
(* Dependencies: stdlib (NArith, ZArith, List, Bool); cp89c_s2_leaf_period *)
(*   (cp89_F, cp89_F_tau_window, cp89_F_tau_window_in, cp89_F_mod).      *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s2_leaf_range.v                                               *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List Bool.

Require Import cp89c_s2_leaf_period.

(* The range test of one point as a boolean, and its meaning.             *)
Definition cp89_F_in_range (x : N) : bool :=
  andb (Z.leb (Z.opp (1 : Z)) (cp89_F x)) (Z.leb (cp89_F x) (4 : Z)).

Lemma cp89_F_in_range_spec : forall x,
  cp89_F_in_range x = true <-> (Z.opp (1 : Z) <= cp89_F x <= 4)%Z.
Proof.
  intro x. unfold cp89_F_in_range. split.
  - intro H. apply andb_true_iff in H. destruct H as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2. split; assumption.
  - intros [H1 H2]. apply andb_true_iff. split; apply Z.leb_le; assumption.
Qed.

(* The scan of the period is stated in the form in which the range lemma  *)
(* uses it, so that no later step has to compare the scan with a folded   *)
(* name of it.                                                           *)
Lemma cp89_F_window_ok_true : forallb cp89_F_in_range cp89_F_tau_window = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cp89_F_range_window : forall r,
  In r cp89_F_tau_window -> (Z.opp (1 : Z) <= cp89_F r <= 4)%Z.
Proof.
  intros r Hin.
  apply (proj1 (cp89_F_in_range_spec r)).
  apply (proj1 (forallb_forall _ _) cp89_F_window_ok_true r Hin).
Qed.

Lemma cp89_F_bounds : forall x, (Z.opp (1 : Z) <= cp89_F x <= 4)%Z.
Proof.
  intro x.
  rewrite (cp89_F_mod x).
  apply cp89_F_range_window.
  apply cp89_F_tau_window_in.
  apply N.mod_upper_bound.
  discriminate.
Qed.
