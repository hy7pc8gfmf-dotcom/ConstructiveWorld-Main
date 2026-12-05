(* ===================================================================== *)
(* File        : cwb_wall_cp89_closed.v                                  *)
(* Mission     : confluence flip leaf closing the canonical              *)
(*               wall_S_cp89_form of the CP-route stem by direct         *)
(*      	        taking of the closed shared-carrier statement:         *)
(*               wall_S_rs12_closed : wall_S_rs12_form, where the two    *)
(*               forms share the nat carriers hl_le_t / hl_lcm_upto and  *)
(*               the wall constants wallcp89_B / wallcp89_M verbatim     *)
(*               (cwb_wall_rs12.v Require Imports cwb_wall_cp89; the     *)
(*               two Definitions unfold to the same type).               *)
(* Statements  : wall_S_cp89 : wall_S_cp89_form.                         *)
(*               Purely constructive, Set-carried, zero axioms, zero     *)
(*               admits, transparent Defined.                            *)
(* Dependencies: cwb_wall_cp89 (form carrier), cwb_wall_rs12_closed      *)
(*               (the closed donor-route theorem).                       *)
(* Provenance  : Track 1 flip leaf, route-collapse blueprint             *)
(*               20261205 (the 20261202 B0 base-change route and the     *)
(*               CP1989 analytic tail retired as spares after the        *)
(*               donor-route closure of the shared statement).           *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Arith.
Require Import cwb_wall_cp89.
Require Import cwb_wall_rs12_closed.

Theorem wall_S_cp89 : wall_S_cp89_form.
Proof.
  exact wall_S_rs12_closed.
Defined.

Print Assumptions wall_S_cp89.
