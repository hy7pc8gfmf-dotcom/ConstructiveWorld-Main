(* Mission: Join aggregation leaf for the balance certificate chain.
   Dependencies: cwb_rs_balanced_leaf_join0s1, cwb_rs_balanced_leaf_join0s2, cwb_rs_balanced_leaf_join0s3.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* The join tree of the donor file, in the order of the donor file. *)
Lemma factorial_join_30030_90090 : rsB_blockCert factorialWeights 30030 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_01 factorial_certificate_02). Qed.
Lemma factorial_join_0_90090 : rsB_blockCert factorialWeights 0 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_00 factorial_join_30030_90090). Qed.
Lemma factorial_join_120120_180180 : rsB_blockCert factorialWeights 120120 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_04 factorial_certificate_05). Qed.
Lemma factorial_join_90090_180180 : rsB_blockCert factorialWeights 90090 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_03 factorial_join_120120_180180). Qed.
Lemma factorial_join_0_180180 : rsB_blockCert factorialWeights 0 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_90090 factorial_join_90090_180180). Qed.
Lemma factorial_join_210210_270270 : rsB_blockCert factorialWeights 210210 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_07 factorial_certificate_08). Qed.
Lemma factorial_join_180180_270270 : rsB_blockCert factorialWeights 180180 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_06 factorial_join_210210_270270). Qed.
Lemma factorial_join_300300_360360 : rsB_blockCert factorialWeights 300300 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_10 factorial_certificate_11). Qed.
Lemma factorial_join_270270_360360 : rsB_blockCert factorialWeights 270270 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_09 factorial_join_300300_360360). Qed.
Lemma factorial_join_180180_360360 : rsB_blockCert factorialWeights 180180 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_180180_270270 factorial_join_270270_360360). Qed.

(* The roster face b2-23: the donor join of the two halves of the
   period, in the order of the donor file. *)
Theorem factorial_join_0_360360 : rsB_blockCert factorialWeights 0 360360.
Proof.
  exact (floorBlock_join factorialWeights 0 180180 360360
           factorial_join_0_180180 factorial_join_180180_360360).
Qed.

Print Assumptions factorial_join_0_360360.
