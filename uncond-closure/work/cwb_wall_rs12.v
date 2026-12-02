(* File: cwb_wall_rs12.v
   Mission: Track 2 wall module stem for wall_S_rs12, the pure nat
     statement forall n >= 3001, lcm(1..4n) <= (649999998767/10^10)^n,
     carried divisor-free as
     hl_le_t (hl_lcm_upto (4*n) * wallcp89_B^n) (wallcp89_M^n).
     DELIVERY STATUS, registered up front: the wall face wall_S_rs12 is
     NOT cast in this revision; the canonical name stays unused.  The
     statement is carried below as the unasserted Set-valued form
     wall_S_rs12_form, because the closing route is not closed at
     birth on three registered counts.  First, the crowns face
     psi_upper_all, which composes the window bound and the recurrence
     step into the constant c0 bound at every point from one on, is
     present only as source; its compiled module is missing and the
     chain beneath it is under reassembly (the interface window
     Hwin : forall m, 601 <= m <= 500000 -> rsiQleT (rsi_psi_ub m)
     (rsis_slope * rsi_QofN m) and the step face Hstep : forall n,
     500000 <= n -> rsiQleT (rsi_psi_ub n) (rsi_QofN n * rsil_slope1021
     + rsi_psi_ub (n/60)) are its declared parameters; no closed
     instance of either face exists yet anywhere in the tree).
     Second, the value transport from the psi bound to the lcm
     comparison has no carrier in the tree: the log kit and the shared
     identity module carry certified rational brackets whose real
     layer reading is annotation only, and no exp carrier, no
     logarithm additivity face and no exp-log transfer face exists
     anywhere on the tree, so the composition lcm(1..N) <= D^N from
     psi(N) <= 4*c0*n < n*ln D has no closing face yet.  Third, the
     constant correction is recorded: the strict constant of the
     certified psi
     carrier is c0 = 103883/100000 (cwb_rs_induct_leaf_struct.v:47,
     cwb_rs_induct_leaf_analytic.v:40); the scaled point constant of
     the rs12 route is its quadruple 4*c0 = 415532/100000, pinned to
     the literal by wallbr_c0_quad_eq of the shared leaf.
     Content cast here: (1) the statement carrier of the wall; (2) the
     certified confluence enclosures of the route at their exact
     rational grain, required from the shared leaf: 415532/100000
     below 6 * ln2_lo, the split-form margin, and the same literal
     below the full split anchor 6 * ln2_lo + 2 * atanhQ_sum(6,
     wallcp89_Rq), the full-form margin, together with the fold
     migration hl_lcm_upto = LcmRange that the value layer will
     consume.  Every face stated or required here is complete, closed
     at birth, and audited by the assumption block at the end.
   Statements: Definition wall_S_rs12_form (Set, unasserted); required
     faces wallbr_lcm_id_lcmrange, wallbr_lcm_eq_lcmrange,
     wallbr_c0_quad_eq, wallbr_rs12_lb_split, wallbr_rs12_lb_anchor.
   Dependencies: Stdlib QArith.QArith, ZArith, Arith, Lia;
     cwb_wall_cp89 (green: carriers hl_id, hl_le_t, hl_lcm_upto,
     wallcp89_B, wallcp89_M, wallcp89_Rq and the pure nat base-swap
     transport), cwb_wall_bridge (green: shared leaf), cwb_cp89_lnkit
     (green: ln2_lo, atanhQ_sum, QltT, QeqT); no Coq.Reals
     import, no classical import; no Axiom, Parameter, Admitted or
     admit; no statement-level Prop.
   Build form: coqc -native-compiler no -q -Q <workdir> ""
     cwb_wall_rs12.v
 *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.

Require Import cwb_wall_cp89.
Require Import cwb_wall_bridge.
Require Import cwb_cp89_lnkit.

Local Open Scope nat_scope.

(* ===================================================================== *)
(* Section 1. The statement carrier of the wall.  The nat carrier and    *)
(* the wall constants are the green ones of the Track 1 wall module;     *)
(* the two wall statements share them verbatim.  The canonical face      *)
(* name wall_S_rs12 stays unused until its closing route is closed at    *)
(* birth; the form below is the machine target that route instantiates.  *)
(* ===================================================================== *)

Definition wall_S_rs12_form : Set :=
  forall n : nat, 3001 <= n ->
    hl_le_t (hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n)
            (Nat.pow wallcp89_M n).

Local Open Scope Q_scope.

(* ===================================================================== *)
(* Section 2. The certified confluence enclosures of the rs12 route,     *)
(* required from the shared leaf and restated here as named checks so    *)
(* the assumption audit of this stem reads the exact set it consumes.    *)
(* ===================================================================== *)

Definition wallrs12_c0_quad : Q := (415532 # 100000)%Q.

Lemma wallrs12_route_quad_pin :
  QeqT wallrs12_c0_quad (4 * (103883 # 100000))%Q.
Proof. exact wallbr_c0_quad_eq. Qed.

Lemma wallrs12_route_lb_split :
  QltT wallrs12_c0_quad (6 * ln2_lo)%Q.
Proof. exact wallbr_rs12_lb_split. Qed.

Lemma wallrs12_route_lb_anchor :
  QltT wallrs12_c0_quad
       (6 * ln2_lo + atanhQ_sum 6 wallcp89_Rq + atanhQ_sum 6 wallcp89_Rq)%Q.
Proof. exact wallbr_rs12_lb_anchor. Qed.

Local Close Scope Q_scope.

(* ===================================================================== *)
(* Section 3. Assumption audit: the faces this stem states or consumes.  *)
(* ===================================================================== *)

Print Assumptions wall_S_rs12_form.
Print Assumptions wallbr_lcm_id_lcmrange.
Print Assumptions wallbr_lcm_eq_lcmrange.
Print Assumptions wallbr_c0_quad_eq.
Print Assumptions wallbr_rs12_lb_split.
Print Assumptions wallbr_rs12_lb_anchor.
Print Assumptions wallrs12_route_quad_pin.
Print Assumptions wallrs12_route_lb_split.
Print Assumptions wallrs12_route_lb_anchor.
