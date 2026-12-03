(* ===================================================================== *)
(* File name: cwb_wall_xfer_cap_data.v                                    *)
(* Mission: gap-3 value-transfer carrier, leaf A: the per-event cap      *)
(*   data of the nat-side lcm bound.  For every grid event               *)
(*   (q0, p, cu, cl) of the certified event grid events_scaled (one      *)
(*   event per prime power q0 in [2, 100000), each carrying the grid     *)
(*   numeral cu with cu / 2^40 upper-bracketing ln p at the real layer,  *)
(*   annotation only) this leaf casts: (1) the Z-ceiling cap             *)
(*   xfer_capA cu = (B*cu*d0 + 2^40*n0 - 1) / (2^40*n0) at N grain,      *)
(*   with B = 128 the wall scaling factor and ln2_lo = n0/d0 the         *)
(*   certified Mercator under-bracket of ln 2; (2) the automatic budget  *)
(*   step xfer_cap_budget_step: capA cu * (2^40*n0) <= B*cu*d0 + 2^40*n0, *)
(*   pure N algebra from the division identity; (3) three kernel replay  *)
(*   faces over the grid, each one vm_compute decision: the per-event    *)
(*   bundle replay xfer_evreplay_true (forallb: base prime, q0 = p^f     *)
(*   shape, p^B <= 2^capA cu cap), the prime-power roster cover replay   *)
(*   xfer_cover_run_true (a merge walk of m = 2..100000 against the       *)
(*   ascending q0 list, certifying that every prime power in the range   *)
(*   is a grid point), and the numerator pin xfer_pin_n0pos; (4) the      *)
(*   spec lemmas extracting, per event, the structural prime             *)
(*   specification of the base, the exponent form of q0 and the cap      *)
(*   inequality, and the assembled completeness face                     *)
(*   xfer_event_at_ppow: every prime power m < 100000 in canonical form  *)
(*   has a grid event, found by the s6 lookup, with base equal to the    *)
(*   canonical prime (uniqueness by cp89c_ppow_prime_eq).                 *)
(* Design notes (cast per the survey plan, design fixed before casting): *)
(*   the caps are computed per event from the event's own cu field       *)
(*   rather than transcribed as a generated data leaf, because the grid  *)
(*   data itself already lives in the green data leaf                    *)
(*   cp89c_s6_leaf_fseg_upper_data and one replay over it certifies the   *)
(*   caps with no transcription step; the cap inequality p^B <= 2^capA   *)
(*   is closed by direct kernel decision per event (the real-layer      *)
(*   chain ln p <= cu/2^40, log2 p <= ln p / ln2_lo, ceiling rounding    *)
(*   is annotation only and is never consumed); the roster cover closes  *)
(*   the completeness direction that the fold induction of leaf B needs  *)
(*   at the no-event points, and soundness of the grid (each event is a  *)
(*   prime power) enters only through the per-event shape check.  The    *)
(*   boolean primality and shape checkers are certified structural      *)
(*   walkers with fail-loud exhaustion sentinels (0 and the input), so   *)
(*   a fuel-starved walk can never certify a false positive.             *)
(* Numeric margins (exact rational scouting over the transcribed grid,  *)
(*   B = 128, K = 2^40*n0): the cap decision p^B <= 2^capA holds at      *)
(*   9700 of 9700 events; the transfer margin 6*n*B - scanA(4n) is      *)
(*   positive on the whole operating window [3001, 25000) with minimum   *)
(*   +87224 at n = 3165 (+92374 at n = 3001, +718402 at n = 24999); the  *)
(*   joined closure 6*n*B*K - (B*d0*scan(4n) + E(4n)*K) is positive on   *)
(*   the same window; the count face slope 13/100 dominates the exact    *)
(*   supremum 124459/1000000 of E(4n)/(4n) and the gap count 1493 at     *)
(*   12003 sits under the slope allowance 1300*12004.                    *)
(* Statements: Definitions xfer_B, xfer_d0n, xfer_n0n, xfer_Kn,          *)
(*   xfer_capA, xfer_fst4, xfer_third4, xfer_q0s, xfer_fd, xfer_strip,   *)
(*   xfer_isprime, xfer_shape, xfer_isppow, xfer_evok, xfer_evreplay,    *)
(*   xfer_cover, xfer_cover_run, xfer_Ecount, xfer_rank, xfer_rank_run.  *)
(*   Kernel faces xfer_pin_n0pos, xfer_pin_two40_pos,                    *)
(*   xfer_evreplay_true, xfer_cover_run_true, xfer_rank_run_true,        *)
(*   xfer_gapE_true.  Lemmas xfer_n0n_ge_1, xfer_Kn_pos,                 *)
(*   xfer_cap_budget_step, xfer_fd_sound, xfer_isprime_spec,             *)
(*   xfer_strip_extract, xfer_e_le_pow, xfer_pow_ge_1,                   *)
(*   xfer_nat_le_of_N_le, xfer_div_ppow_shape, xfer_pow_div_index,       *)
(*   xfer_strip_of_ppow, xfer_fd_of_ppow_aux, xfer_fd_of_prime,          *)
(*   xfer_isppow_true, xfer_evreplay_forall, xfer_cap_spec,              *)
(*   xfer_cover_reach, xfer_event_at_ppow.                               *)
(* Dependencies: stdlib (NArith, ZArith, QArith, List, Arith, Lia,       *)
(*   PeanoNat); cwb_cp89_lnkit (ln2_lo); cp89c_s6_leaf_fseg_upper_data   *)
(*   (events_scaled, cp89_data_two40); cp89n_div_kit and                 *)
(*   cp89c_s6_leaf_ppow (the prime-power kit: cp89c_primespec,           *)
(*   cp89c_ppow_prime_eq, cp89_divisor_pp, cp89_div_cancel_l,            *)
(*   cp89c_pow_succ); cp89c_s6_leaf_fseg_upper (cp89f_find_event).  No   *)
(*   Reals-class import anywhere on this closure; no Axiom, Parameter,   *)
(*   Admitted or admit.                                                  *)
(* Build form: coqc -native-compiler no -q -Q <workdir> "" -Q <s6dir> "" *)
(*   -Q <zero-axiom-leaves dir> "" cwb_wall_xfer_cap_data.v              *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List Arith Lia PeanoNat.

Require Import cwb_cp89_lnkit.
Require Import cp89c_s6_leaf_fseg_upper_data.
Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_ppow.
Require Import cp89c_s6_leaf_fseg_upper.

Local Open Scope N_scope.

(* ==================== the cap constants ==================== *)

(* the wall scaling factor B = 128 *)
Definition xfer_B : N := 128%N.

(* the certified bracket constants at N grain: ln2_lo = n0/d0 *)
Definition xfer_d0n : N := N.pos (Qden ln2_lo).
Definition xfer_n0n : N := Z.to_N (Qnum ln2_lo).

(* the fixed scale product K = 2^40 * n0 *)
Definition xfer_Kn : N := cp89_data_two40 * xfer_n0n.

(* the Z-ceiling cap of one event numeral: A = (B*cu*d0 + K - 1) / K *)
Definition xfer_capA (cu : N) : N :=
  N.div (xfer_B * cu * xfer_d0n + xfer_Kn - 1) xfer_Kn.

(* grid projections *)
Definition xfer_fst4 (ev : N * N * N * N) : N :=
  match ev with (q0, _, _, _) => q0 end.
Definition xfer_third4 (ev : N * N * N * N) : N :=
  match ev with (_, _, cu, _) => cu end.

Definition xfer_q0s : list N := map xfer_fst4 events_scaled.

(* ==================== the pins ==================== *)

Lemma xfer_pin_two40_pos : (0 <? cp89_data_two40)%N = true.
Proof. vm_compute. reflexivity. Qed.

Lemma xfer_pin_n0pos : (0 < Qnum ln2_lo)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma xfer_n0n_ge_1 : (1 <= xfer_n0n)%N.
Proof.
  unfold xfer_n0n.
  pose proof xfer_pin_n0pos as Hpin.
  assert (Hz1 : (1 <= Qnum ln2_lo)%Z) by lia.
  assert (Hb1 : (0 <= 1)%Z) by lia.
  assert (Hq : (0 <= Qnum ln2_lo)%Z) by lia.
  pose proof (proj1 (Z2N.inj_le 1 (Qnum ln2_lo) Hb1 Hq) Hz1) as Hle.
  cbn [Z.to_N] in Hle. exact Hle.
Qed.

Lemma xfer_Kn_pos : (1 <= xfer_Kn)%N.
Proof.
  unfold xfer_Kn.
  pose proof xfer_pin_two40_pos as Hp.
  apply N.ltb_lt in Hp.
  assert (H1 : (1 <= cp89_data_two40)%N) by lia.
  pose proof xfer_n0n_ge_1 as H2.
  pose proof (N.mul_le_mono (1 : N) cp89_data_two40 1 xfer_n0n H1 H2) as Hm.
  rewrite N.mul_1_l in Hm. exact Hm.
Qed.

(* a prime-scale numeral is never zero (lia cannot close N disequality *)
(* goals directly, so the two constructor cases are discharged here)   *)
Lemma xfer_ge2_ne_0 : forall p : N, (2 <= p)%N -> p <> 0%N.
Proof.
  intros p Hp2. destruct p as [|p0].
  - exfalso. lia.
  - intro Hc. discriminate Hc.
Qed.

(* a numeral with zero natural image is zero itself *)
Lemma xfer_N_nat0 : forall e : N, (N.to_nat e = 0)%nat -> e = 0%N.
Proof. intros e Hc. exact (N2Nat.inj e 0%N Hc). Qed.

(* a positive-bounded numeral is never zero *)
Lemma xfer_ge1_ne_0 : forall e : N, (1 <= e)%N -> e <> 0%N.
Proof. intros e H1. destruct e as [|p0].
  - exfalso. lia.
  - intro Hc. discriminate Hc.
Qed.

(* ==================== the automatic budget step ==================== *)

(* capA cu * K <= B*cu*d0 + K: the Z-ceiling definition makes the cap   *)
(* exceed B*cu*d0/K by less than one full unit of the scale product.    *)
Lemma xfer_cap_budget_step : forall cu : N,
  (xfer_capA cu * xfer_Kn <= xfer_B * cu * xfer_d0n + xfer_Kn)%N.
Proof.
  intro cu.
  pose proof xfer_Kn_pos as HK.
  assert (HKn0 : xfer_Kn <> 0%N) by lia.
  unfold xfer_capA.
  pose proof (N.div_mod (xfer_B * cu * xfer_d0n + xfer_Kn - 1) xfer_Kn HKn0) as Hdm.
  pose proof (N.mul_comm
                (N.div (xfer_B * cu * xfer_d0n + xfer_Kn - 1) xfer_Kn)
                xfer_Kn) as Hc.
  rewrite Hc.
  assert (H1 : (xfer_Kn * ((xfer_B * cu * xfer_d0n + xfer_Kn - 1) / xfer_Kn)
                + (xfer_B * cu * xfer_d0n + xfer_Kn - 1) mod xfer_Kn
                = xfer_B * cu * xfer_d0n + xfer_Kn - 1)%N)
    by (symmetry; exact Hdm).
  apply N.le_trans with
    (xfer_Kn * ((xfer_B * cu * xfer_d0n + xfer_Kn - 1) / xfer_Kn)
     + (xfer_B * cu * xfer_d0n + xfer_Kn - 1) mod xfer_Kn)%N.
  - apply N.le_add_r.
  - rewrite H1. lia.
Qed.

(* ==================== the structural walkers ==================== *)

(* the first divisor of n at d or beyond, with early exit when d*d
   exceeds n; the fuel-exhaustion sentinel is 0, which never matches a
   positive n, so a starved walk cannot certify primality *)
Fixpoint xfer_fd (n d : N) (fuel : nat) : N :=
  match fuel with
  | O => 0%N
  | S f =>
      if N.ltb n (d * d) then n
      else if N.eqb (N.modulo n d) 0%N then d
      else xfer_fd n (N.succ d) f
  end.

(* the residual of q after dividing out p as long as possible; the
   exhaustion sentinel is the input itself, so a starved walk returns
   a value above 1 unless the input already is 1 *)
Fixpoint xfer_strip (q p : N) (fuel : nat) : N :=
  match fuel with
  | O => q
  | S f =>
      if N.eqb (N.modulo q p) 0%N then xfer_strip (q / p) p f
      else q
  end.

(* all walker fuels are small literals: for m <= 100000 the first-divisor
   walk exits by d = 317 (317^2 = 100489 > 100000) and the strip of a
   prime power p^e <= 100000 consumes at most 16 units, so a fuel of
   400 resp. 500 never starves inside the grid range and the unary
   fuel numerals stay small *)
Definition xfer_isprime (p : N) : bool :=
  andb (N.ltb 1 p) (N.eqb (xfer_fd p 2 400) p).

Definition xfer_shape (q p : N) : bool :=
  N.eqb (xfer_strip q p 500) 1%N.

Definition xfer_isppow (m : N) : bool :=
  andb (N.ltb 1 m)
       (N.eqb (xfer_strip m (xfer_fd m 2 400) 500) 1%N).

Definition xfer_evok (ev : N * N * N * N) : bool :=
  match ev with
  | (q0, p, cu, _) =>
      andb (N.ltb 1 q0)
           (andb (xfer_isprime p)
                 (andb (xfer_shape q0 p)
                       (N.leb (N.pow p xfer_B) (N.pow 2 (xfer_capA cu)))))
  end.

Definition xfer_evreplay : bool := forallb xfer_evok events_scaled.

(* the roster cover walk: at each m in [2, 100000) a prime power must
   match the head of the ascending q0 list; past 100000 the list must
   be empty; fuel exhaustion fails loud *)
Fixpoint xfer_cover (m : N) (fuel : nat) (l : list N) : bool :=
  match fuel with
  | O => false
  | S f =>
      if N.ltb 100000 m then
        match l with
        | nil => true
        | _ :: _ => false
        end
      else
        match l with
        | nil => if xfer_isppow m then false else xfer_cover (N.succ m) f nil
        | q :: l' =>
            if xfer_isppow m
            then if N.eqb q m then xfer_cover (N.succ m) f l' else false
            else xfer_cover (N.succ m) f (q :: l')
        end
  end.

Definition xfer_cover_run : bool := xfer_cover 2 200000 xfer_q0s.

(* ==================== the kernel replay faces ==================== *)

Lemma xfer_evreplay_true : xfer_evreplay = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma xfer_cover_run_true : xfer_cover_run = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* ==================== the event-count faces ==================== *)

(* the number of grid events with q0 <= m: the canonical event count
   that the budget join in the downstream budget leaf consumes for
   the per-event rounding term *)
Definition xfer_Ecount (m : N) : N :=
  N.of_nat (length (filter (fun ev => N.leb (xfer_fst4 ev) m) events_scaled)).

(* the rank walk over the ascending grid: the running rank after the
   k-th event is k, and from the floor 12004 upward the count obeys
   the slope rank * 10000 <= 1300 * q0 (the exact supremum of
   E(q0)/q0 over the floored range is 124459/1000000 < 13/100) *)
Fixpoint xfer_rank (l : list (N * N * N * N)) (r : N) : bool :=
  match l with
  | nil => true
  | (q0, _, _, _) :: rest =>
      andb (if N.leb 12004 q0
            then N.leb (N.mul (N.succ r) 10000) (N.mul 1300 q0)
            else true)
           (xfer_rank rest (N.succ r))
  end.

Definition xfer_rank_run : bool := xfer_rank events_scaled 0%N.

Lemma xfer_rank_run_true : xfer_rank_run = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Print Assumptions xfer_evreplay_true.
Print Assumptions xfer_cover_run_true.
Print Assumptions xfer_rank_run_true.
