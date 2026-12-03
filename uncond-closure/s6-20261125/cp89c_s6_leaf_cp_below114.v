(* ===================================================================== *)
(* File: cp89c_s6_leaf_cp_below114.v                                     *)
(* Mission: the c_P segment below 114. The certified Q-valued replay of  *)
(*   the pp113 prime-power list is recast as an explicit function psiN.  *)
(*   The running replay accumulator of the segment is built once as the  *)
(*   prefix list cp89c_pp_accs (each step adds the per-prime rational    *)
(*   upper piece U(p) = cp89_data_logp_ub p and reduces), and psiN x is  *)
(*   the value of that accumulator at the last event point at most x,   *)
(*   read out by a cheap walk; psiN is piecewise constant between        *)
(*   events. The finite per-event check psiN q <= c_P * q at the 40     *)
(*   event points is closed by vm_compute in a single pass. Two         *)
(*   structural steps lift the finite check to every point: the         *)
(*   largest-event step (between-jumps constancy, psiN x = psiN of the  *)
(*   largest event point <= x) and the monotone multiplication by the   *)
(*   positive constant c_P (the ratio decrease between jumps). The      *)
(*   deliverable is psi_le_cp_below114_finite_segment for every nat x   *)
(*   with 1 <= x <= 113.                                                *)
(*   Scope of the certificate: the constant is cp89_data_cP             *)
(*   = 1038821 # 1000000, certified here by the vm_compute finite       *)
(*   check at all 40 event points of the pp113 list. On that list,      *)
(*   which the stock leaf certifies strictly sorted, the walk value of  *)
(*   psiN at an event point equals the running replay accumulator up    *)
(*   to and including that event, so the finite check re-certifies the  *)
(*   per-event replay bound through the explicit function psiN. The     *)
(*   function psiN is the defined certified replay upper function of    *)
(*   this segment, not the analytic Chebyshev psi = ln (lcm_upto x);    *)
(*   the bridge psi <= psiN (the per-prime bound ln p <= U(p)) lives    *)
(*   on the real-carried side and is not cast in this leaf. For         *)
(*   x = 1 no event is selected and psiN 1 = 0.                         *)
(* Statements: Fixpoints cp89c_pp_accs_bld, cp89c_pp_psiwalk,           *)
(*   cp89c_pp_maxev; Definitions cp89c_pp_accs, psiN,                   *)
(*   cp89c_pp_finite_check; Lemmas cp89c_pp_psiwalk_ext,                *)
(*   cp89c_Nmax_ub_r, cp89c_Nmax_ub_l, cp89c_pp_maxev_le,               *)
(*   cp89c_pp_maxev_max, cp89c_pp_maxev_event, cp89c_pp113_first_event, *)
(*   cp89c_pp113_psi_1_zero, cp89c_pp_finite_check_true,                *)
(*   cp89c_pp_event_check, cp89c_pp_psi_at_largest_event,               *)
(*   cp89c_cP_qN_mult_mono; Theorem psi_le_cp_below114_finite_segment.  *)
(* Dependencies: stdlib (NArith, ZArith, QArith, List, Lia); the leaf   *)
(*   module leaf_pp113 (the pp113 event list, the per-prime upper       *)
(*   pieces cp89_data_logp_ub, the constant cp89_data_cP, and the Q     *)
(*   helpers cp89_data_qN and cp89_data_Q0 reached along leaf_pp113's   *)
(*   own dependency line). No Reals-class module is required.           *)
(* Build form: coqc -native-compiler no -q                              *)
(*   -Q D:/ComplexAnalysis/attn/r1-cast-20261120/s6-20261125 ""         *)
(*   -Q D:/ComplexAnalysis/attn/confluence-base-20261125/zero-axiom-leaves "" *)
(*   cp89c_s6_leaf_cp_below114.v                                        *)
(* ===================================================================== *)

From Stdlib Require Import NArith ZArith QArith List Lia.

Require Import leaf_pp113.

(* ---------- the certified replay as an explicit Q function ---------- *)

(* The running replay accumulator: walking the event list in order,
   every event appends the previous accumulator with the per-prime
   upper piece U(p) of its prime added and reduced. The list is built
   once, in a single pass. *)
Fixpoint cp89c_pp_accs_bld (evs : list (N * N * N)) (acc : Q) : list Q :=
  match evs with
  | nil => nil
  | (q, p, e) :: rest =>
      let a2 := Qred (Qplus acc (cp89_data_logp_ub p)) in
      a2 :: cp89c_pp_accs_bld rest a2
  end.

Definition cp89c_pp_accs : list Q := cp89c_pp_accs_bld pp113 cp89_data_Q0.

(* The readout walk: at the event points of the list at most x the
   running value is replaced by the precomputed prefix accumulator,
   elsewhere it is kept. The walk performs no rational arithmetic, so
   every evaluation of psiN is cheap. *)
Fixpoint cp89c_pp_psiwalk (evs : list (N * N * N)) (accs : list Q) (x : N) (acc : Q) : Q :=
  match evs with
  | nil => acc
  | (q, p, e) :: rest =>
      match accs with
      | nil => acc
      | a :: accs' =>
          if N.leb q x
          then cp89c_pp_psiwalk rest accs' x a
          else cp89c_pp_psiwalk rest accs' x acc
      end
  end.

(* The segment function below 114: the certified replay upper value at
   each integer point x. It is a defined function built from certified
   pieces, an upper estimate of the segment; this leaf proves its own
   bound and claims no identity with the analytic psi. *)
Definition psiN (x : N) : Q := cp89c_pp_psiwalk pp113 cp89c_pp_accs x cp89_data_Q0.

(* The largest event point of the list that is at most x; the value 0
   when no event is selected. *)
Fixpoint cp89c_pp_maxev (evs : list (N * N * N)) (x : N) : N :=
  match evs with
  | nil => 0%N
  | (q, p, e) :: rest =>
      if N.leb q x then N.max q (cp89c_pp_maxev rest x) else cp89c_pp_maxev rest x
  end.

(* ---------- structural steps over an arbitrary event list ---------- *)

(* Selection is decided pointwise: two thresholds selecting the same
   events give the same walk value. *)
Lemma cp89c_pp_psiwalk_ext :
  forall (evs : list (N * N * N)) (accs : list Q) (x y : N) (acc : Q),
    (forall q p e : N, In (q, p, e) evs -> N.leb q x = N.leb q y) ->
    cp89c_pp_psiwalk evs accs x acc = cp89c_pp_psiwalk evs accs y acc.
Proof.
  induction evs as [| [[q p] e] rest IH]; intros accs x y acc Hsel.
  - destruct accs; reflexivity.
  - destruct accs as [| a accs']; simpl; try reflexivity.
    rewrite (Hsel q p e (or_introl eq_refl)).
    destruct (N.leb q y).
    + apply (IH accs').
      intros q' p' e' Hin. apply (Hsel q' p' e'). right. exact Hin.
    + apply (IH accs').
      intros q' p' e' Hin. apply (Hsel q' p' e'). right. exact Hin.
Qed.

(* The largest selected point is within the threshold. *)
Lemma cp89c_pp_maxev_le :
  forall (evs : list (N * N * N)) (x : N), (cp89c_pp_maxev evs x <= x)%N.
Proof.
  induction evs as [| [[a pa] ea] rest IH]; intro x; simpl.
  - apply N.le_0_l.
  - destruct (N.leb a x) eqn:En.
    + apply N.max_lub; [exact (proj1 (N.leb_le a x) En) | apply IH].
    + apply IH.
Qed.

(* A point at most either argument of a maximum is at most the maximum. *)
Lemma cp89c_Nmax_ub_r : forall a m q : N, (q <= m)%N -> (q <= N.max a m)%N.
Proof.
  intros a m q H. destruct (N.le_gt_cases a m) as [Hle | Hgt].
  - rewrite (N.max_r a m Hle). exact H.
  - assert (Hge : (m <= a)%N) by lia.
    rewrite (N.max_l a m Hge). lia.
Qed.

Lemma cp89c_Nmax_ub_l : forall a m q : N, (q <= a)%N -> (q <= N.max a m)%N.
Proof.
  intros a m q H. destruct (N.le_gt_cases a m) as [Hle | Hgt].
  - rewrite (N.max_r a m Hle). lia.
  - assert (Hge : (m <= a)%N) by lia.
    rewrite (N.max_l a m Hge). exact H.
Qed.

(* Every selected event point is at most the largest selected point. *)
Lemma cp89c_pp_maxev_max :
  forall (evs : list (N * N * N)) (x q p e : N),
    In (q, p, e) evs -> (q <= x)%N -> (q <= cp89c_pp_maxev evs x)%N.
Proof.
  induction evs as [| [[a pa] ea] rest IH]; intros x q p e Hin Hqx; simpl in *.
  - destruct Hin.
  - destruct Hin as [Heq | Hin].
    + injection Heq as Ha Hpb Hpc. subst a.
      destruct (N.leb q x) eqn:En.
      * apply cp89c_Nmax_ub_l. apply N.le_refl.
      * assert (Hnc : ~ (q <= x)%N) by exact (proj1 (N.leb_nle q x) En).
        lia.
    + destruct (N.leb a x) eqn:Ea.
      * apply cp89c_Nmax_ub_r. exact (IH x q p e Hin Hqx).
      * exact (IH x q p e Hin Hqx).
Qed.

(* The largest selected point is either 0 or the point of an event of
   the list. *)
Lemma cp89c_pp_maxev_event :
  forall (evs : list (N * N * N)) (x : N),
    cp89c_pp_maxev evs x = 0%N \/ (exists p e : N, In (cp89c_pp_maxev evs x, p, e) evs).
Proof.
  induction evs as [| [[a pa] ea] rest IH]; intro x; simpl.
  - left. reflexivity.
  - destruct (N.leb a x) eqn:Ea.
    + destruct (N.max_dec a (cp89c_pp_maxev rest x)) as [Hd | Hd].
      * right. exists pa, ea. left. rewrite Hd. reflexivity.
      * destruct (IH x) as [H0 | [p [e Hin]]].
        -- left. rewrite Hd. exact H0.
        -- right. exists p, e. right. rewrite Hd. exact Hin.
    + destruct (IH x) as [H0 | [p [e Hin]]].
      * left. exact H0.
      * right. exists p, e. right. exact Hin.
Qed.

(* ---------- the finite check, closed by computation ---------- *)

(* The first event of the pp113 list, the prime power 2. *)
Lemma cp89c_pp113_first_event : In ((2, 2, 1)%N) pp113.
Proof. unfold pp113. simpl. left. reflexivity. Qed.

(* At x = 1 no event of the pp113 list is selected, so the segment
   function is the zero of Q. *)
Lemma cp89c_pp113_psi_1_zero : psiN (1%N) = cp89_data_Q0.
Proof. unfold psiN. vm_compute. reflexivity. Qed.

(* ---------- between-jumps constancy and the ratio step ---------- *)

(* Between two consecutive jumps the segment function is constant: its
   value at x equals its value at the largest event point at most x. *)
Lemma cp89c_pp_psi_at_largest_event :
  forall x : N, psiN x = psiN (cp89c_pp_maxev pp113 x).
Proof.
  intro x. unfold psiN.
  apply (cp89c_pp_psiwalk_ext pp113 cp89c_pp_accs x (cp89c_pp_maxev pp113 x) cp89_data_Q0).
  intros q p e Hin.
  destruct (N.leb q x) eqn:En.
  - assert (Hq : (q <= cp89c_pp_maxev pp113 x)%N).
    { apply (cp89c_pp_maxev_max pp113 x q p e Hin).
      exact (proj1 (N.leb_le q x) En). }
    rewrite (proj2 (N.leb_le q (cp89c_pp_maxev pp113 x)) Hq). reflexivity.
  - assert (Hnx : ~ (q <= x)%N) by exact (proj1 (N.leb_nle q x) En).
    assert (Hnm : ~ (q <= cp89c_pp_maxev pp113 x)%N).
    { intro Hc. apply Hnx. pose proof (cp89c_pp_maxev_le pp113 x) as Hle. lia. }
    rewrite (proj2 (N.leb_nle q (cp89c_pp_maxev pp113 x)) Hnm). reflexivity.
Qed.

(* The finite check: at each of the 40 event points q of the pp113
   list, the segment value psiN q is at most c_P * q. This is the
   certificate for the constant 1038821 # 1000000 on the whole
   segment, recomputed through the explicit function psiN in a single
   pass. *)

(* From this point the body of psiN is sealed against kernel
   conversion: unfolding it re-runs the 40-step replay inside the
   kernel reduction and makes the check of any later lemma mentioning
   psiN explode. The vm_compute tactic used by the data lemmas below
   evaluates the body regardless of this hint, so the finite checks
   are unaffected. *)
Opaque psiN.

Definition cp89c_pp_finite_check : bool :=
  forallb (fun ev : N * N * N =>
             match ev with
             | (q, p, e) =>
                 Qle_bool (psiN q) (Qmult cp89_data_cP (cp89_data_qN q))
             end) pp113.

Lemma cp89c_pp_finite_check_true : cp89c_pp_finite_check = true.
Proof. unfold cp89c_pp_finite_check. vm_compute. reflexivity. Qed.

Lemma cp89c_pp_event_check :
  forall q p e : N, In (q, p, e) pp113 ->
    Qle_bool (psiN q) (Qmult cp89_data_cP (cp89_data_qN q)) = true.
Proof.
  intros q p e Hin.
  pose proof cp89c_pp_finite_check_true as H.
  unfold cp89c_pp_finite_check in H.
  rewrite forallb_forall in H.
  exact (H (q, p, e) Hin).
Qed.

(* Multiplication by the constant c_P is monotone in the point, at the
   level cleared by Qle: the value c_P * q shrinks when the point
   does, which is the decrease of the ratio between two jumps. *)
Lemma cp89c_cP_qN_mult_mono :
  forall a b : N, (a <= b)%N ->
    (Qmult cp89_data_cP (cp89_data_qN a) <= Qmult cp89_data_cP (cp89_data_qN b))%Q.
Proof.
  intros a b Hab.
  unfold Qle, Qmult, cp89_data_qN, cp89_data_cP.
  cbn [Qnum Qden].
  assert (Hz : (Z.of_N a <= Z.of_N b)%Z) by exact (proj1 (N2Z.inj_le a b) Hab).
  nia.
Qed.

(* ---------- the deliverable: the c_P segment on [1, 113] ---------- *)

Theorem psi_le_cp_below114_finite_segment :
  forall x : nat, (1 <= x)%nat -> (x <= 113)%nat ->
    Qle_bool (psiN (N.of_nat x)) (Qmult cp89_data_cP (cp89_data_qN (N.of_nat x))) = true.
Proof.
  intros x Hx1 Hx113.
  destruct x as [| x1]; [lia |].
  destruct x1 as [| x2].
  - assert (E1 : (N.of_nat 1 = 1)%N) by reflexivity.
    rewrite E1.
    rewrite cp89c_pp113_psi_1_zero.
    vm_compute. reflexivity.
  - assert (Hx2 : (2 <= N.of_nat (S (S x2)))%N) by (cbn; lia).
    pose proof (cp89c_pp_maxev_le pp113 (N.of_nat (S (S x2)))) as Hmle.
    pose proof (cp89c_pp_maxev_max pp113 (N.of_nat (S (S x2))) 2 2 1
                  cp89c_pp113_first_event Hx2) as Hm2.
    destruct (cp89c_pp_maxev_event pp113 (N.of_nat (S (S x2)))) as [H0 | [p [e Hin]]].
    + lia.
    + assert (Hchk :
          Qle_bool (psiN (cp89c_pp_maxev pp113 (N.of_nat (S (S x2)))))
                   (Qmult cp89_data_cP
                          (cp89_data_qN (cp89c_pp_maxev pp113 (N.of_nat (S (S x2)))))) = true)
        by (apply (cp89c_pp_event_check (cp89c_pp_maxev pp113 (N.of_nat (S (S x2)))) p e Hin)).
      pose proof (cp89c_pp_psi_at_largest_event (N.of_nat (S (S x2)))) as Heq.
      assert (HleQ :
          (Qmult cp89_data_cP (cp89_data_qN (cp89c_pp_maxev pp113 (N.of_nat (S (S x2))))) <=
           Qmult cp89_data_cP (cp89_data_qN (N.of_nat (S (S x2)))))%Q)
        by (apply cp89c_cP_qN_mult_mono; exact Hmle).
      apply (proj2 (Qle_bool_iff (psiN (N.of_nat (S (S x2))))
                                 (Qmult cp89_data_cP (cp89_data_qN (N.of_nat (S (S x2))))))).
      rewrite Heq.
      apply (Qle_trans _
               (Qmult cp89_data_cP (cp89_data_qN (cp89c_pp_maxev pp113 (N.of_nat (S (S x2))))))).
      * exact (proj1 (Qle_bool_iff _ _) Hchk).
      * exact HleQ.
Qed.

Print Assumptions psi_le_cp_below114_finite_segment.
Print Assumptions cp89c_pp_finite_check_true.
Print Assumptions cp89c_pp113_psi_1_zero.
Print Assumptions cp89c_pp_psi_at_largest_event.
