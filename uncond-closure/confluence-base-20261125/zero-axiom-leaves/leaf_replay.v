(* ===================================================================== *)
(* File name: leaf_replay                                             *)
(* Mission: the two-sided grid replay of the 2.41 segment below 100000 at *)
(*   the fixed scale 2^40: one walker accumulates the ceil'd upper    *)
(*   bounds resp. the floor'd lower bounds and checks, per event, the *)
(*   upper domain q >= 114 against Lplus_cert * q and (27/26) * q,    *)
(*   the lower domain q >= 227 against Lminus_cert * (next - 1) and   *)
(*   (25/26) * (next - 1), the last event against 100000 - 1. The     *)
(*   stretch [114,121) is covered by the segment-start checks at 114  *)
(*   in leaf_pp113. Every accumulated integer stays below ~100 bits,  *)
(*   so the vm_compute replay is cheap; the primary-form margins were *)
(*   measured generator-side as 0.4925 resp. 2.9975 log units.        *)
(* Statement inventory: Definitions: cp89_data_acc_replay, cp89_data_acc_replay_run. *)
(*   Lemmas: the replay truth.                                        *)
(* Dependencies: stdlib only (NArith, ZArith, QArith, List), leaf modules: *)
(*   leaf_events_e                                                    *)
(* Build form: coqc -native-compiler no -q -Q "D:/ComplexAnalysis/attn/r1-cast-20261120/work" "" "D:/ComplexAnalysis/attn/r1-cast-20261120/work/leaf_replay.v" *)
(* ===================================================================== *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_events_e.


Fixpoint cp89_data_acc_replay (evs : list (N * N * N * N)) (acc_u acc_l : N)
                              : bool :=
  match evs with
  | nil => true
  | ev :: rest =>
      match ev with
      | (q, p, cu, cl) =>
          let acc_u2 := N.add acc_u cu in
          let acc_l2 := N.add acc_l cl in
          let next_q := match rest with
                        | (q2, _, _, _) :: _ => q2
                        | nil => (100000 : N)
                        end in
          let chk_u := if N.leb (114 : N) q
                       then andb (N.leb (N.mul (10000000000 : N) acc_u2)
                                        (N.mul (10383834979 : N)
                                               (N.mul q cp89_data_two40)))
                                  (N.leb (N.mul (26 : N) acc_u2)
                                         (N.mul (27 : N) (N.mul q cp89_data_two40)))
                       else true in
          let chk_l := if N.leb (227 : N) q
                       then andb (N.leb (N.mul (9617766067 : N)
                                                  (N.mul (N.pred next_q) cp89_data_two40))
                                        (N.mul (10000000000 : N) acc_l2))
                                  (N.leb (N.mul (25 : N)
                                                  (N.mul (N.pred next_q) cp89_data_two40))
                                         (N.mul (26 : N) acc_l2))
                       else true in
          andb chk_u (andb chk_l (cp89_data_acc_replay rest acc_u2 acc_l2))
      end
  end.
Definition cp89_data_acc_replay_run : bool :=
  cp89_data_acc_replay events_scaled (0 : N) (0 : N).
Lemma cp89_data_acc_replay_true : cp89_data_acc_replay_run = true.
Proof. vm_compute. reflexivity. Qed.



Print Assumptions cp89_data_acc_replay_true.

