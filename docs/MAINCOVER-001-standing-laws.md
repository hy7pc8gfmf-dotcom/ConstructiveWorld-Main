# MAINCOVER-001 standing laws (naked-form experience cards, batch=MAINCOVER-001)

## Law 1: vo re-verify = Rocq version x OCaml build double-pin
WX3-01 chain A: ZT145 vo was built with OCaml 5.3.0; local rocqchk 9.3.0 built with OCaml 5.5.2 -> vo intern Fatal Error despite same Rocq 9.3.0. Cross-machine vo re-verification must double-pin both the Rocq version AND the OCaml build generation. Evidence: work/logs/dsl43.rocqchk.mac.leg3.log:6-10.
Trigger: any cross-machine .vo verification.

## Law 2: closure generation drift
ab_def.v Bcal_7..40 had been QeqT/zzId-ified while dsl43 expected the pre-QeqT Z.eqb generation; that generation's sources were Windows-only. Re-verification against a drifted closure generation is a content red, not a host defect; re-dispatch to the generation-owning host.
Trigger: type errors resolving to renamed/re-formed dependency lemmas after a closure refresh.

## Law 3: api write-heavy replica lag
During 1947-blob bulk upload via the api golden IP, GET reads served stale states (main=4d51176, commit objects 404) minutes after verified 200 writes. Truth reads after heavy api writes must go through fresh commit-list style reads, not object GETs on recently written shas.
Trigger: bulk api write campaigns followed by immediate object reads.

## Law 4: base_tree cascade carries no deletions
git trees API cascade with base_tree only applies additions/updates; parent-era paths absent from the chunk entries silently survive. Every cover/replacement push needs an explicit deletion pass (sha:null entries for cloud-paths-absent-from-target) plus a triple-zero assert (missing=0 extra=0 drift=0) against the certified target tree.
Trigger: any tree-replacement landing.

## Law 5: ghproxy push false-positive
git push via ghproxy returned "Everything up-to-date" while the cloud ref had not moved (verified via api golden IP). Push verification must use the api branches endpoint (fresh read), never the proxy's own success text.
Trigger: any push through URL-prefix mirrors.
