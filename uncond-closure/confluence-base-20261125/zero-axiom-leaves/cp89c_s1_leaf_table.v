(* ===================================================================== *)
(* File name: cp89c_s1_leaf_table.v                                      *)
(* Mission: the m = 17 weight table as a function face.  cp89_R17 is     *)
(*   the support of v (15 entries), cp89_v is the table itself with the  *)
(*   value 0 off the support, cp89_v_of_vtab reads the emitted data      *)
(*   table vtab, and one computational lemma pins the agreement of the   *)
(*   two tables on a 21-point window.                                    *)
(* Statement inventory: cp89_R17, cp89_v, cp89_v_window,                 *)
(*   cp89_v_of_vtab, cp89_v_window_ok (Definitions);                     *)
(*   cp89_v_window_ok_true (Lemma, closed by vm_compute).                *)
(* Dependencies: stdlib (NArith, ZArith, List); leaf_machine (vtab).     *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s1_leaf_table.v                                               *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List.

Require Import leaf_machine.

(* v(k) equals the Moebius function for 1 <= k <= 16, with the four long *)
(* entries 30, 42, 110 and 182.  The index 17 is excluded.  The zero     *)
(* entries 4, 8, 9, 12 and 16 are covered by the default value of        *)
(* cp89_v.  The window holds the support, the zero entries and the       *)
(* excluded index, so the pin compares the two tables at every index at  *)
(* or below 17 and at every long entry.                                  *)

Definition cp89_R17 : list N :=
  ((1 : N) :: (2 : N) :: (3 : N) :: (5 : N) :: (6 : N) :: (7 : N) ::
   (10 : N) :: (11 : N) :: (13 : N) :: (14 : N) :: (15 : N) :: (30 : N) ::
   (42 : N) :: (110 : N) :: (182 : N) :: nil)%N.

Definition cp89_v (k : N) : Z :=
  if N.eqb k (1 : N) then (1 : Z)
  else if N.eqb k (2 : N) then (Z.opp (1 : Z))
  else if N.eqb k (3 : N) then (Z.opp (1 : Z))
  else if N.eqb k (5 : N) then (Z.opp (1 : Z))
  else if N.eqb k (6 : N) then (1 : Z)
  else if N.eqb k (7 : N) then (Z.opp (1 : Z))
  else if N.eqb k (10 : N) then (1 : Z)
  else if N.eqb k (11 : N) then (Z.opp (1 : Z))
  else if N.eqb k (13 : N) then (Z.opp (1 : Z))
  else if N.eqb k (14 : N) then (1 : Z)
  else if N.eqb k (15 : N) then (1 : Z)
  else if N.eqb k (30 : N) then (Z.opp (1 : Z))
  else if N.eqb k (42 : N) then (Z.opp (1 : Z))
  else if N.eqb k (110 : N) then (Z.opp (1 : Z))
  else if N.eqb k (182 : N) then (1 : Z)
  else (0 : Z).

Definition cp89_v_window : list N :=
  ((1 : N) :: (2 : N) :: (3 : N) :: (4 : N) :: (5 : N) :: (6 : N) ::
   (7 : N) :: (8 : N) :: (9 : N) :: (10 : N) :: (11 : N) :: (12 : N) ::
   (13 : N) :: (14 : N) :: (15 : N) :: (16 : N) :: (17 : N) :: (30 : N) ::
   (42 : N) :: (110 : N) :: (182 : N) :: nil)%N.

Definition cp89_v_of_vtab (k : N) : Z :=
  fold_right (fun kv acc => if N.eqb (fst kv) k then snd kv else acc)
             (0 : Z) vtab.

Definition cp89_v_window_ok : bool :=
  forallb (fun k => Z.eqb (cp89_v k) (cp89_v_of_vtab k)) cp89_v_window.

Lemma cp89_v_window_ok_true : cp89_v_window_ok = true.
Proof. vm_compute. reflexivity. Qed.
