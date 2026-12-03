# Tailchain four-face coqchk baseline (20261126)

Tier-2 (full dependency closure, uncapped, coqchk -silent -o), machine-local, concurrent
with live workflows (CPU contention noted; numbers are upper bounds):

| face | PA (zero-axiom criterion) | coqchk -norec (tier-1) | coqchk full closure (tier-2) | axioms |
|---|---|---|---|---|
| tlS_stirling_error | 37/37 Closed | - | rc=0 in 24s | <none> |
| tlT_theorem2 | 95/95 Closed | - | rc=0 in 22s | <none> |
| tlL_lemma3 | 118/118 Closed | rc=0 in 2s | rc=0 in 5586s (93 min) | <none> |
| tlC_corollary1 | 52/52 Closed | rc=0 in 11s | rc=0 in 8861s (148 min) | <none> |

Closure note: tlL/tlC closures kernel-recheck the upstream S1/S2 period-machine leaves
(big data terms); the slow face is the dependency closure, not the module content
(chunk probe: first single-lemma chunk alone exceeds 150s). All four faces green on
both tiers. This file is the tier-2 baseline of record per EXP-20261125-0001.
