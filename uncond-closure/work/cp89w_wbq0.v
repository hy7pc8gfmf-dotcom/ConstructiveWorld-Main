(* ===================================================================== *)
(* File name: cp89w_wbq0.v                                               *)
(* Mission: shared definitions for the certified bridge segment of D2:   *)
(*   the per-entry N-level inequality re-checker cp89w_wbchk (34^n <=    *)
(*   prod_n * 25^n over the emitted window entry lists), the four        *)
(*   272-entry quarter slices of the two certs_gen entry halves, the     *)
(*   firstn/skipn slice identities and the list-append re-checker        *)
(*   identity. The four heavy per-quarter vm_compute re-checks live in   *)
(*   the sibling modules cp89w_wbq1..cp89w_wbq4 so each compile process  *)
(*   stays at a small peak footprint; this base module is light.         *)
(* Statement inventory: Definition cp89w_wbchk, cp89w_e1..cp89w_e4;      *)
(*   lemmas cp89w_wbchk_app, cp89w_entries_a_eq, cp89w_entries_b_eq.     *)
(* Dependencies: stdlib (ZArith NArith Arith Bool List); certs_gen (the  *)
(*   window entry list halves cp89_data_win_entries_a/b).                *)
(* Build form: coqc -native-compiler no -q -Q <workdir> "" cp89w_wbq0.v  *)
(* ===================================================================== *)

From Stdlib Require Import ZArith NArith Arith Bool List.
Require Import certs_gen.

Local Notation pow := N.pow (only parsing).

(* per-entry N-level inequality re-checker: 34^n <= prod_n * 25^n *)
Fixpoint cp89w_wbchk (l : list (N * N)) : bool :=
  match l with
  | nil => true
  | pr :: rest =>
      match pr with
      | (n, v) => andb (N.leb (pow 34 n) (v * pow 25 n)) (cp89w_wbchk rest)
      end
  end.

Lemma cp89w_wbchk_app : forall l1 l2 : list (N * N),
  cp89w_wbchk (l1 ++ l2) = andb (cp89w_wbchk l1) (cp89w_wbchk l2).
Proof.
  induction l1 as [|[n v] t IH]; intro l2; cbn [app cp89w_wbchk].
  - reflexivity.
  - rewrite IH, andb_assoc. reflexivity.
Qed.

(* the halves are further split into quarters so each vm_compute
   re-check stays within a small peak footprint (spec 3.5 cost note) *)
Definition cp89w_e1 : list (N * N) := firstn 272 cp89_data_win_entries_a.
Definition cp89w_e2 : list (N * N) := skipn 272 cp89_data_win_entries_a.
Definition cp89w_e3 : list (N * N) := firstn 272 cp89_data_win_entries_b.
Definition cp89w_e4 : list (N * N) := skipn 272 cp89_data_win_entries_b.

Lemma cp89w_entries_a_eq : cp89_data_win_entries_a = cp89w_e1 ++ cp89w_e2.
Proof. symmetry. apply firstn_skipn. Qed.

Lemma cp89w_entries_b_eq : cp89_data_win_entries_b = cp89w_e3 ++ cp89w_e4.
Proof. symmetry. apply firstn_skipn. Qed.
