(* ===================================================================== *)
(* File        : qwall_flip_rs12.v                                      *)
(* Mission     : the canonical flip of the Q-line rs12 wall: the         *)
(*               statement carrier wall_S_rs12_form of cwb_wall_rs12    *)
(*               (:75-78) asserted under its canonical face name        *)
(*               wall_S_rs12 as a Theorem.  Route: (1) psi_upper_all    *)
(*               (cwb_rs_induct_leaf_crowns) fed with BOTH closed       *)
(*               instances hwin_window (cwb_wall_hwin_closed) and       *)
(*               cwb_wall_hstep_closed_thm (cwb_wall_hstep_closed)      *)
(*               gives the psi-side bound at every point -- this        *)
(*               composition was type-checked PA-Closed by the 12-04    *)
(*               probe _qw_flip_probe_20261204 and the closed kit-wave  *)
(*               face consumed below feeds it exactly this way; (2) the *)
(*               psi-side bound is carried to the lcm comparison by the *)
(*               outer-window closer outer_wall_full_of_psi             *)
(*               (cwb_wall_outer_window :847, via outer_xfer_lcm64_N    *)
(*               and wallcp89_swap_transport), whose zero-hypothesis    *)
(*               assertion wall_S_rs12_closed is cast in the kit-wave   *)
(*               leaf cwb_wall_rs12_closed (20261205 09:23, fresh vo    *)
(*               436f7121000160bc, PA-Closed re-verified first-hand by  *)
(*               the probe _qwflip_rs12_bprobe on the current tree).    *)
(* Status note : the alternative count-3 carrier qwall_psi_lcm_full     *)
(*               (Require-based route of work order QWALL-DUAL-         *)
(*               20261203) is NOT consumed by this revision: its        *)
(*               dependency leaf qwall_psi_value_layer had no .vo (five *)
(*               compile attempts by the sibling lane and one by this   *)
(*               seat all killed mid-grind with zero Error lines,       *)
(*               1300+ CPU-seconds in the qwall_fold region, log frozen *)
(*               at line 551; the P1 face stays open and a future seat  *)
(*               may re-route through it via work/_qwflip_rs12_vl_      *)
(*               compile.cmd).  The B=128 variant at qwall_rs12.v:784   *)
(*               is a weak auxiliary face and is NOT consumed.          *)
(* Statements  : Theorem wall_S_rs12 : wall_S_rs12_form.  Plus route    *)
(*               Check pins (statement-level, zero persistent surface): *)
(*               both closed instances and the two-premise composition. *)
(* Dependencies: cwb_wall_cp89 (wallcp89_B, wallcp89_M carriers),       *)
(*               cwb_wall_rs12 (the carrier wall_S_rs12_form, vo green),*)
(*               cwb_rs_induct, cwb_rs_induct_leaf_struct,              *)
(*               cwb_rs_induct_leaf_analytic, cwb_rs_induct_leaf_crowns *)
(*               (psi_upper_all), cwb_wall_hwin_closed (hwin_window,    *)
(*               PA-Closed), cwb_wall_hstep_closed                     *)
(*               (cwb_wall_hstep_closed_thm, PA-Closed),                *)
(*               cwb_wall_rs12_closed (wall_S_rs12_closed, kit wave     *)
(*               20261205, consumed read-only, PA-Closed first-hand).   *)
(* References  : work order QWALL-DUAL-20261203 (canonical-name gate    *)
(*               law); shared_task_cache-20261203.json q_canonical_     *)
(*               faces.wall_S_rs12 (20261204 erratum: B = wallcp89_B =  *)
(*               10^10, NOT 128); _qw_flip_probe_20261204.v (the 12-04  *)
(*               composition probe); _qwflip_rs12_bprobe.v (the 12-05   *)
(*               route-B first-hand probe).                             *)
(* Constructivity: no Axiom, Parameter, Admitted or admit; no Coq.Reals *)
(*               import; no classical import; the flip is a transparent *)
(*               Defined theorem whose single consumer is the closed    *)
(*               kit-wave face; every face closes under the global      *)
(*               context.                                               *)
(* Build       : coqc -native-compiler no -bytecode-compiler yes -q     *)
(*               -Q <work> "" -Q <tailchain> "" -Q <zero-axiom-leaves>  *)
(*               "" -Q <shared-leaf> "" -Q <s6> "" -Q <p2leaves> ""     *)
(*               -Q <work>/kit/kit "" qwall_flip_rs12.v                 *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import NArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.QArith.

Require Import cwb_rs_induct.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_induct_leaf_analytic.
Require Import cwb_rs_induct_leaf_crowns.
Require Import cwb_wall_hwin_closed.
Require Import cwb_wall_hstep_closed.
Require Import cwb_wall_cp89.
Require Import cwb_wall_rs12.
Require Import cwb_wall_rs12_closed.

Local Open Scope nat_scope.

(* ==================== Section 1. route pins (statement-level) ======= *)

(* the two closed instances of the route, verbatim the 12-04 probe     *)
(* shapes: the window instance (antecedent one) and the recurrence     *)
(* instance (antecedent two), both PA-Closed on the current tree       *)
Check (hwin_window :
  forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q).
Check (cwb_wall_hstep_closed_thm : cwb_wall_hstep_form).

(* the psi-side bound at every point: the two-premise crowns           *)
(* composition, type-checked on the two closed instances; the closed   *)
(* face consumed in Section 2 feeds exactly this composition to the    *)
(* outer-window closer outer_wall_full_of_psi                         *)
Check (fun Hwin : forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
         rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q =>
       psi_upper_all Hwin cwb_wall_hstep_closed_thm).

(* ==================== Section 2. the canonical flip ================= *)

(* the carrier wall_S_rs12_form (cwb_wall_rs12.v:75-78) asserted under *)
(* its canonical face name; proof = the kit-wave closed face           *)
(* wall_S_rs12_closed (cwb_wall_rs12_closed), i.e. outer_wall_full_    *)
(* of_psi applied to psi_upper_all fed with both closed instances      *)
Theorem wall_S_rs12 : wall_S_rs12_form.
Proof.
  exact wall_S_rs12_closed.
Defined.

(* ==================== Section 3. the assumption audit ============== *)

Print Assumptions wall_S_rs12.
