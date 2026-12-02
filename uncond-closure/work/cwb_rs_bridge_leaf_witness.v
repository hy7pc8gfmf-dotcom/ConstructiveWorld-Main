(* ===================================================================== *)
(* File        : cwb_rs_bridge_leaf_witness.v                            *)
(* Mission     : roster faces b2-54 and b2-55 of part 5, module          *)
(*               cwb_rs_bridge: the witness block family of the donor    *)
(*               Rosser Schoenfeld module RS12/PsiWitness.lean lines 21  *)
(*               and 61, cast on the pure constructive surface.  Face    *)
(*               vonMangoldt_eq_zero_of_coprime_factors recasts the      *)
(*               donor statement: if 1 < a < n, a divides n and a is     *)
(*               coprime to n/a, then the von Mangoldt reading at n is   *)
(*               zero.  On this surface the von Mangoldt function        *)
(*               travels as the nat track Lambda of the weighted leaf,   *)
(*               whose zero reading is the value 1 (the non prime power  *)
(*               encoding of the base prime track), and the face states  *)
(*               the boolean equality of Lambda n with 1.  The proof is  *)
(*               the donor argument: a prime power decomposition of n    *)
(*               together with the coprime split forces one factor of   *)
(*               the split to the unit, contradicting the strict split   *)
(*               bounds, via the green euclid and lambda base faces of   *)
(*               the weighted kit and the bounded common divisor cap.    *)
(*               Face checkWitnessBlock_sound recasts the donor soundness *)
(*               of a block of supplied factorization witnesses: kernel  *)
(*               acceptance of the hint block march yields the exact     *)
(*               accumulator target equality at the block end and the    *)
(*               certified unit scaled slope cap at every window point,  *)
(*               the true-name bridge of the green accumulator and       *)
(*               guard faces of the certs leaf (cwb_checkHintBlock_acc   *)
(*               and cwb_checkHintBlock_guard), in the donor conclusion  *)
(*               shape.  The certified rational reading: the cap         *)
(*               693148*acc <= 8310632*m composes with the exact unit    *)
(*               scale cQ = 693148/8000000 to the slope constant         *)
(*               1038829/1000000 = 8310632/8000000.                      *)
(* Dependencies: Stdlib List, PeanoNat, Lia, Nia, QArith.QArith,         *)
(*               ZArith, Lqa; cwb_rs_weighted (the Lambda nat track and  *)
(*               its kit), cwb_rs_induct (the Set carried carriers and   *)
(*               the hint block machinery), and the certs leaf           *)
(*               cwb_rs_induct_leaf_certs.                               *)
(* References  : donor RosserSchoenfeld/RS12/PsiWitness.lean lines 21    *)
(*               and 61.                                                 *)
(* Constructivity: statement faces carried by Set; exact rationals only, *)
(*               no floats; no Coq.Reals import, no classical import,    *)
(*               no Axiom, Parameter, Admitted or admit; every face      *)
(*               closed at birth.                                        *)
(* Build form  : coqc -native-compiler no -q -Q <workdir> ""             *)
(*               cwb_rs_bridge_leaf_witness.v.                           *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.
Require Import cwb_rs_induct.
Require Import cwb_rs_induct_leaf_certs.

(* ==================== the local carrier bridges ======================= *)

Lemma rsbw_zzNatLeT_imp_le : forall a b : nat,
  zzNatLeT a b -> (a <= b)%nat.
Proof.
  intros a b H. unfold zzNatLeT in H.
  destruct (Nat.leb a b) eqn:E.
  - exact (proj1 (Nat.leb_le a b) E).
  - destruct H.
Qed.

Lemma rsbw_zzNatLeT_of_le : forall a b : nat,
  (a <= b)%nat -> zzNatLeT a b.
Proof.
  intros a b H. unfold zzNatLeT.
  rewrite (proj2 (Nat.leb_le a b) H). exact tt.
Qed.

(* ==================== the common divisor cap ========================== *)

(* A positive multiplier bounds every value from below by itself. *)
Lemma rsb_nat_le_mul_self : forall n p : nat,
  (1 <= p)%nat -> (n <= n * p)%nat.
Proof.
  intros n p Hp. induction n as [| n IH].
  - cbn [Nat.mul]. lia.
  - cbn [Nat.mul]. lia.
Qed.

(* Any common divisor of a coprime pair is at most one. *)
Lemma rsb_gcd_common_cap : forall d a m : nat,
  Nat.gcd a m = 1%nat -> Nat.divide d a -> Nat.divide d m ->
  (d <= 1)%nat.
Proof.
  intros d a m Hg Hda Hdm.
  pose proof (Nat.gcd_greatest a m d Hda Hdm) as Hd.
  rewrite Hg in Hd.
  destruct Hd as [q Hq].
  destruct d as [| d'].
  - lia.
  - destruct q as [| q'].
    + rewrite Nat.mul_0_l in Hq. lia.
    + assert (Hle : (S d' <= S d' * S q')%nat)
        by (apply rsb_nat_le_mul_self; lia).
      rewrite (Nat.mul_comm (S d') (S q')) in Hle.
      lia.
Qed.

(* ==================== the prime power coprime descent ================== *)

(* A prime power splits by a coprime factorization only at the unit:
   if p prime, p^(k+1) factors as a coprime product, then one factor is
   one.  The descent runs the euclid split one power of p at a time. *)
Lemma rsb_prime_pow_coprime_absurd :
  forall p k a m : nat,
    is_prime_b p = true -> (2 <= p)%nat ->
    Nat.gcd a m = 1%nat -> Nat.pow p (S k) = (a * m)%nat ->
    a = 1%nat \/ m = 1%nat.
Proof.
  intro p. induction k as [| k IH];
    intros a m Hpr Hp Hg Hpow.
  - assert (Hdv : Nat.divide p (a * m)%nat).
    { exists 1%nat. rewrite Nat.mul_1_l, <- Nat.pow_1_r.
      symmetry. exact Hpow. }
    destruct (rsTL_euclid p a m Hpr Hp Hdv) as [Hpa | Hpm].
    + destruct Hpa as [q Hq].
      right.
      rewrite Hq in Hpow.
      assert (Hc : (q * m)%nat = 1%nat).
      { apply (proj1 (Nat.mul_cancel_r (q * m) 1%nat p ltac:(lia))).
        rewrite Nat.mul_1_l.
        rewrite Nat.pow_1_r, <- Nat.mul_assoc, (Nat.mul_comm p m),
                Nat.mul_assoc in Hpow.
        symmetry. exact Hpow. }
      destruct q as [| q']; [lia | ].
      destruct m as [| m']; [lia | ].
      assert (Hmm : (S m' <= S q' * S m')%nat).
      { rewrite (Nat.mul_comm (S q') (S m')).
        apply rsb_nat_le_mul_self. lia. }
      lia.
    + destruct Hpm as [q Hq].
      left.
      rewrite Hq in Hpow.
      assert (Hc : (a * q)%nat = 1%nat).
      { apply (proj1 (Nat.mul_cancel_r (a * q) 1%nat p ltac:(lia))).
        rewrite Nat.mul_1_l.
        rewrite Nat.pow_1_r, Nat.mul_assoc in Hpow.
        symmetry. exact Hpow. }
      destruct m as [| m']; [lia | ].
      destruct a as [| a']; [lia | ].
      assert (Haa : (S a' <= S a' * q)%nat)
        by (apply rsb_nat_le_mul_self; lia).
      lia.
  - assert (Hdv : Nat.divide p (a * m)%nat).
    { exists (Nat.pow p (S k)).
      rewrite (Nat.mul_comm (Nat.pow p (S k)) p).
      rewrite Nat.pow_succ_r' in Hpow.
      rewrite <- Hpow.
      reflexivity. }
    destruct (rsTL_euclid p a m Hpr Hp Hdv) as [Hpa | Hpm].
    + destruct Hpa as [a1 Ha1].
      assert (Hg1 : Nat.gcd a1 m = 1%nat).
      { destruct (Nat.eq_dec (Nat.gcd a1 m) 1%nat) as [E | E].
        - exact E.
        - exfalso.
          assert (Hcap : (Nat.gcd a1 m <= 1)%nat).
          { apply (rsb_gcd_common_cap (Nat.gcd a1 m) a m Hg).
            - apply Nat.divide_trans with (m := a1%nat).
              + apply Nat.gcd_divide_l.
              + exists p. rewrite Ha1, (Nat.mul_comm p a1). reflexivity.
            - apply Nat.gcd_divide_r. }
          destruct (Nat.eq_dec (Nat.gcd a1 m) 0%nat) as [Ez | Ez].
          + apply Nat.gcd_eq_0 in Ez.
            destruct Ez as [Ea1 Em0].
            pose proof (Nat.pow_le_mono_r p 1 (S (S k))
                          ltac:(lia) ltac:(lia)) as Hple.
            rewrite Ha1 in Hpow.
            rewrite Ea1 in Hpow.
            rewrite Nat.mul_0_l in Hpow.
            rewrite Nat.pow_1_r in Hple.
            lia.
          + lia.
      }
      rewrite Nat.pow_succ_r' in Hpow.
      rewrite Ha1 in Hpow.
      assert (Hpow' : (Nat.pow p (S k) = a1 * m)%nat).
      { apply (proj1 (Nat.mul_cancel_r (Nat.pow p (S k)) (a1 * m) p ltac:(lia))).
        rewrite (Nat.mul_comm (Nat.pow p (S k)) p).
        replace ((a1 * m) * p)%nat with ((a1 * p) * m)%nat
          by (rewrite <- (Nat.mul_assoc a1 m p), (Nat.mul_comm m p),
                     (Nat.mul_assoc a1 p m); reflexivity).
        exact Hpow. }
      destruct (IH a1 m Hpr Hp Hg1 Hpow') as [E1 | E1].
      * right.
        destruct k as [| k'].
        -- exfalso.
           rewrite E1 in Hpow'. rewrite Nat.mul_1_l in Hpow'.
           rewrite Nat.pow_succ_r' in Hpow'. rewrite Nat.pow_0_r in Hpow'.
           rewrite Nat.mul_1_r in Hpow'.
           rewrite E1 in Ha1. rewrite Nat.mul_1_l in Ha1.
           assert (Ham : (a = m)%nat) by lia.
           rewrite Ham in Hg. rewrite Nat.gcd_diag in Hg.
           lia.
        -- exfalso.
           assert (Hcap : (p <= 1)%nat).
           { apply (rsb_gcd_common_cap p a m Hg).
             - rewrite E1 in Ha1. rewrite Nat.mul_1_l in Ha1.
               exists 1%nat. rewrite Nat.mul_1_l. exact Ha1.
             - rewrite E1 in Hpow'. rewrite Nat.mul_1_l in Hpow'.
               exists (Nat.pow p (S k')). rewrite <- Hpow'.
               rewrite Nat.pow_succ_r'. apply Nat.mul_comm. }
           lia.
      * right. exact E1.
    + destruct Hpm as [m1 Hm1].
      assert (Hg1 : Nat.gcd a m1 = 1%nat).
      { destruct (Nat.eq_dec (Nat.gcd a m1) 1%nat) as [E | E].
        - exact E.
        - exfalso.
          assert (Hcap : (Nat.gcd a m1 <= 1)%nat).
          { apply (rsb_gcd_common_cap (Nat.gcd a m1) a m Hg).
            - apply Nat.gcd_divide_l.
            - apply Nat.divide_trans with (m := m1%nat).
              + apply Nat.gcd_divide_r.
              + exists p. rewrite Hm1, (Nat.mul_comm p m1). reflexivity. }
          destruct (Nat.eq_dec (Nat.gcd a m1) 0%nat) as [Ez | Ez].
          + apply Nat.gcd_eq_0 in Ez.
            destruct Ez as [Ea0 Em1].
            pose proof (Nat.pow_le_mono_r p 1 (S (S k))
                          ltac:(lia) ltac:(lia)) as Hple.
            rewrite Hm1 in Hpow.
            rewrite Ea0 in Hpow.
            rewrite Nat.mul_0_l in Hpow.
            rewrite Nat.pow_1_r in Hple.
            lia.
          + lia.
      }
      rewrite Nat.pow_succ_r' in Hpow.
      rewrite Hm1 in Hpow.
      assert (Hpow' : (Nat.pow p (S k) = a * m1)%nat).
      { apply (proj1 (Nat.mul_cancel_r (Nat.pow p (S k)) (a * m1) p ltac:(lia))).
        rewrite (Nat.mul_comm (Nat.pow p (S k)) p).
        replace ((a * m1) * p)%nat with (a * (m1 * p))%nat
          by (rewrite Nat.mul_assoc; reflexivity).
        exact Hpow. }
      destruct (IH a m1 Hpr Hp Hg1 Hpow') as [E1 | E1].
      * left. exact E1.
      * left.
        destruct k as [| k'].
        -- exfalso.
           rewrite E1 in Hpow'. rewrite Nat.mul_1_r in Hpow'.
           rewrite Nat.pow_succ_r' in Hpow'. rewrite Nat.pow_0_r in Hpow'.
           rewrite Nat.mul_1_r in Hpow'.
           rewrite E1 in Hm1. rewrite Nat.mul_1_l in Hm1.
           assert (Ham : (a = m)%nat) by lia.
           rewrite Ham in Hg. rewrite Nat.gcd_diag in Hg.
           lia.
        -- exfalso.
           assert (Hcap : (p <= 1)%nat).
           { apply (rsb_gcd_common_cap p a m Hg).
             - rewrite E1 in Hpow'. rewrite Nat.mul_1_r in Hpow'.
               exists (Nat.pow p (S k')). rewrite <- Hpow'.
               rewrite Nat.pow_succ_r'. apply Nat.mul_comm.
             - rewrite E1 in Hm1. rewrite Nat.mul_1_l in Hm1.
               exists 1%nat. rewrite Nat.mul_1_l. exact Hm1. }
           lia.
Qed.

(* ==================== face vonMangoldt_eq_zero_of_coprime_factors ===== *)

(* Donor face: proper coprime factors rule out prime powers without
   primality testing.  The nat track zero reading of the von Mangoldt
   function is the value 1. *)
Theorem vonMangoldt_eq_zero_of_coprime_factors :
  forall n a : nat,
    zzNatLeT 2 a -> zzNatLeT (S a) n ->
    zzBoolT (Nat.eqb (Nat.modulo n a) 0) ->
    rsTnatEqT (Nat.gcd a (Nat.div n a)) 1 ->
    zzBoolT (Nat.eqb (Lambda n) 1).
Proof.
  intros n a Ha2 Han Hmod Hgcd.
  pose proof (rsbw_zzNatLeT_imp_le _ _ Ha2) as Ha2n.
  pose proof (rsbw_zzNatLeT_imp_le _ _ Han) as Hann.
  pose proof (rsTnatEqT_imp_eq _ _ Hgcd) as Hg.
  destruct (Nat.eq_dec (Lambda n) 1%nat) as [Heq | Hne].
  - unfold zzBoolT. rewrite Heq. exact tt.
  - exfalso.
    pose proof (rsTL_lambda_ge1 n) as Hge1.
    assert (Hp2 : (2 <= Lambda n)%nat) by lia.
    destruct (rsTL_lambda_base n Hp2) as [k [Hk1 [Hpow Hpr]]].
    assert (Ha0 : (0 < a)%nat) by lia.
    pose proof (Nat.div_mod n a ltac:(lia)) as Hdm.
    assert (Hmod0 : Nat.modulo n a = 0%nat).
    { destruct (Nat.eqb (Nat.modulo n a) 0) eqn:E.
      - apply Nat.eqb_eq. exact E.
      - destruct Hmod. }
    rewrite Hmod0, Nat.add_0_r in Hdm.
    destruct k as [| k].
    + rewrite Nat.pow_0_r in Hpow. lia.
    + assert (Hpw : (Nat.pow (Lambda n) (S k) = a * Nat.div n a)%nat)
        by lia.
      destruct (rsb_prime_pow_coprime_absurd (Lambda n) k a (Nat.div n a)
                  Hpr Hp2 Hg Hpw) as [E1 | E1].
      * lia.
      * rewrite E1 in Hdm. lia.
Qed.

(* ==================== face checkWitnessBlock_sound, PsiWitness 61 ===== *)

(* Donor face: soundness of a block of supplied factorization witnesses.
   Kernel acceptance yields the exact accumulator target equality at the
   block end and the certified unit scaled slope cap at every window
   point, in the donor conclusion shape. *)
Theorem checkWitnessBlock_sound :
  forall (cs : list Z) (start win : nat) (nz acc target : Z),
    zzZEqT (Z.of_nat start) nz ->
    zzBoolT (cwb_checkHintBlock start nz cs acc target win) ->
    prod
      (zzZEqT ((acc + cwb_sumHints cs)%Z) target)
      (forall m : nat,
         zzNatLeT (S start) m -> zzNatLeT m (start + length cs) ->
         zzNatLeT win m ->
         zzZLeT (693148 * (acc + cwb_sumHints (firstn (m - start) cs)))
                (8310632 * Z.of_nat m)%Z).
Proof.
  intros cs start win nz acc target Hnz Hcheck.
  pose proof (rsi_zEqT_eq _ _ Hnz) as Heq.
  split.
  - exact (cwb_checkHintBlock_acc cs start nz acc target win Hcheck).
  - intros m H1 H2 H3.
    pose proof (rsbw_zzNatLeT_imp_le _ _ H1) as Hn1.
    pose proof (rsbw_zzNatLeT_imp_le _ _ H2) as Hn2.
    pose proof (rsbw_zzNatLeT_imp_le _ _ H3) as Hn3.
    exact (cwb_checkHintBlock_guard cs start win nz acc target m
             Hcheck Heq ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

(* The zero assumption account of the deliverable faces. *)
Print Assumptions vonMangoldt_eq_zero_of_coprime_factors.
Print Assumptions checkWitnessBlock_sound.
