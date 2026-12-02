(* ====================================================================== *)
(* File        : cwb_rs_balanced_bridge.v                                 *)
(* Mission     : re-expose, under one module, the two theorems            *)
(*               factorial_join_0_360360 and factorial_certificate_11    *)
(*               already proved in cwb_rs_balanced_leaf_join0 and        *)
(*               cwb_rs_balanced_leaf_cert11; this module carries no new *)
(*               statement of its own.                                   *)
(* Dependencies: cwb_rs_balanced_leaf_join0 and cwb_rs_balanced_leaf_    *)
(*               cert11 of the same directory.                           *)
(* References  : RosserSchoenfeld/RS12/FactorialData.lean line 78 and    *)
(*               RosserSchoenfeld/RS12/FactorialData11.lean line 2060.   *)
(* Constructivity: no axiom, no classical import, no float; both         *)
(*               theorems are closed under the global context.           *)
(* Build       : coqc -native-compiler no -q -Q . "" on this file, after *)
(*               the two dependency files.                               *)
(* ====================================================================== *)
Require Export cwb_rs_balanced_leaf_join0.
Require Export cwb_rs_balanced_leaf_cert11.

Check factorial_join_0_360360.
Check factorial_certificate_11.
