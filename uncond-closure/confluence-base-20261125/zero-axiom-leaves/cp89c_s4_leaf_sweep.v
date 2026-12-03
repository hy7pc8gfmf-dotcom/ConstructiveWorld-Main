(* ===================================================================== *)
(* File name: cp89c_s4_leaf_sweep.v                                      *)
(* Mission: completeness of the emitted event grid, the computational    *)
(*   part.  The prime powers up to 100000 are enumerated inside the      *)
(*   proof assistant by a divisor scan, independently of the generator:  *)
(*   for every q in [2, 100000] the least divisor at least 2 is found,   *)
(*   and q is kept when it is a power of that divisor.  One              *)
(*   computational lemma states that this enumeration equals the (q, p)  *)
(*   view of the emitted events.                                         *)
(* Statement inventory: cp89_spf, cp89_pp_event, cp89_pps_of,            *)
(*   cp89_expected_pps, cp89_events_qp (Definitions and Fixpoints);      *)
(*   cp89_sweep_eq (Lemma, closed by vm_compute).                        *)
(* Dependencies: stdlib (NArith, ZArith, List); leaf_machine              *)
(*   (cp89_data_powcheck); leaf_events_e (events_scaled);                 *)
(*   cp89c_s2_leaf_period (cp89_seqN).                                   *)
(* Build form: coqc -native-compiler no -q -Q "workdir" ""               *)
(*   cp89c_s4_leaf_sweep.v                                               *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith List.

Require Import leaf_machine.
Require Import leaf_events_e.
Require Import cp89c_s2_leaf_period.

(* The least divisor at least d of q, by a scan over the integers from   *)
(* d.  The scan stops with q when d * d exceeds q.                        *)
Fixpoint cp89_spf (fuel : nat) (d q : N) : option N :=
  match fuel with
  | O => None
  | S f =>
      if N.ltb q (d * d)
      then Some q
      else if N.eqb (N.modulo q d) 0%N
           then Some d
           else cp89_spf f (N.succ d) q
  end.

(* q with its least divisor p, when q is a power of p. *)
Definition cp89_pp_event (q : N) : option (N * N) :=
  match cp89_spf 400 2%N q with
  | Some p => if cp89_data_powcheck 20 q p then Some (q, p) else None
  | None => None
  end.

Fixpoint cp89_pps_of (l : list N) : list (N * N) :=
  match l with
  | nil => nil
  | x :: r =>
      match cp89_pp_event x with
      | Some qp => qp :: cp89_pps_of r
      | None => cp89_pps_of r
      end
  end.

(* The prime powers up to 100000 in ascending order, by the scan. *)
Definition cp89_expected_pps : list (N * N) := cp89_pps_of (cp89_seqN 99999%nat 2%N).

(* The (q, p) view of the emitted events. *)
Definition cp89_events_qp : list (N * N) :=
  map (fun e : N * N * N * N => match e with (q, p, _, _) => (q, p) end) events_scaled.

Lemma cp89_sweep_eq : cp89_expected_pps = cp89_events_qp.
Proof. vm_compute. reflexivity. Qed.
