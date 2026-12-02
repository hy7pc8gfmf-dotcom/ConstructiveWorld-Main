#!/usr/bin/env bash
# uncond-closure certification lane (L1, self-hosted Windows) — canon furnace shape.
#   Stage A build:      coqdep -> topo -> bytecode-flagged coqc, 8-way leaf layers,
#                       cpu_guard v3 wrapped (TL98 -AllowG3), fail-loud per layer.
#   Stage B certify:    cert world (278 .v + .vo + order.txt, flat single -Q world) ->
#                       vendored parallel_chk.sh (canon machine), K=10 root-grouped lanes,
#                       union-coverage assert, staggered lanes, merged group logs.
# Green verdict chain: RECOMP-ALL-GREEN total=278 -> COQCHK_ALL_PASS.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE" || { echo UNCERT-PWD-FAIL; exit 20; }
COQC="D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqc.exe"
COQDEP="D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqdep.exe"
COQCHK="D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqchk.exe"
GUARD="D:/ComplexAnalysis/规范术语/温控协议/cpu_guard_v3.ps1"
ROOTWIN="$(cygpath -w "$HERE")"
mkdir -p _ci_logs

echo "::group::gate1 poison-token guard (pre-build fail-fast)"
POISON=$(ls work/*.v tailchain-20261125/*.v tailchain-20261125/p2leaves/*.v s6-20261125/*.v confluence-base-20261125/zero-axiom-leaves/*.v 2>/dev/null | grep -v "/_" | xargs grep -ln "Lra\|Psatz\|ClassicalDedekindReals\|FunctionalExtensionality\|Micromega\|Admitted\|^Axiom \|^Parameter \|Conjecture " 2>/dev/null | wc -l)
echo "GATE1-HITS=$POISON"
[ "$POISON" = "0" ] || { echo "GATE1-RED: 公理壳线毒词命中——fail-loud"; exit 2; }
echo "::endgroup::"

echo "::group::Stage A build (order-of-layers topology; BUILD_MAX_FAILS=1 first-error fail-loud per layer, 白皮书 v1.6 §16)"
FILES=$(ls work/*.v tailchain-20261125/*.v tailchain-20261125/p2leaves/*.v s6-20261125/*.v confluence-base-20261125/zero-axiom-leaves/*.v 2>/dev/null | grep -v "/_" | while read -r f; do b=$(basename "$f"); case "$b" in _*|probe_*) ;; *) printf "%s\n" "$f";; esac; done)
NF=$(echo "$FILES" | grep -c .)
echo "UNCERT-SET=$NF"

rm -f _ci_logs/deps.txt _ci_logs/coqdep.err _ci_logs/batch_*
echo "$FILES" | split -l 120 - _ci_logs/batch_
for b in _ci_logs/batch_*; do
  "$COQDEP" -Q work "" -Q tailchain-20261125 "" -Q confluence-base-20261125/zero-axiom-leaves "" -Q s6-20261125 "" -Q tailchain-20261125/p2leaves "" $(cat "$b") >> _ci_logs/deps.txt 2>>_ci_logs/coqdep.err
done
python _topo.py < _ci_logs/deps.txt > _ci_logs/layers.txt 2> _ci_logs/topo.err
if [ "$?" != "0" ]; then echo UNCERT-TOPO-FAIL; head -5 _ci_logs/topo.err; exit 2; fi

cat > _recompile_ci.cmd <<ZZEOF
@echo off
cd /d $ROOTWIN
"$COQC" -native-compiler no -bytecode-compiler yes -q -Q $ROOTWIN\\work "" -Q $ROOTWIN\\tailchain-20261125 "" -Q $ROOTWIN\\tailchain-20261125\\p2leaves "" -Q $ROOTWIN\\confluence-base-20261125\\zero-axiom-leaves "" -Q $ROOTWIN\\s6-20261125 "" %1 > $ROOTWIN\\_ci_logs\\%~nx1.log 2>&1
cmd /c exit %ERRORLEVEL%
ZZEOF
sed -i 's/$/\r/' _recompile_ci.cmd

cat > _recomp_one_ci.sh <<ZZEOF
#!/bin/bash
f="\$1"
v="\${f%.v}.vo"
if [ -f "\$v" ]; then echo "SKIP \$f"; exit 0; fi
w=\$(cygpath -w "\$f")
powershell -ExecutionPolicy Bypass -File "$GUARD" -Command "cmd /c $HERE\\_recompile_ci.cmd \$w" -TempLimit 98 -AllowG3 -MaxWaitSec 28800 >/dev/null 2>&1
g=\$?
if [ "\$g" = "0" ] && [ -f "\$v" ]; then echo "OK \$f"; else echo "FAIL \$f g=\$g"; fi
ZZEOF

TOTOK=0; TOTSKIP=0; LN=0
while read -r layer; do
  LN=$((LN + 1))
  PASS=$(echo "$layer" | tr " " "\n" | xargs -P 8 -I XX bash _recomp_one_ci.sh XX | sort)
  OKL=$(echo "$PASS" | grep -c "^OK")
  SKPL=$(echo "$PASS" | grep -c "^SKIP")
  FAILL=$(echo "$PASS" | grep "^FAIL" | head -3)
  TOTOK=$((TOTOK + OKL)); TOTSKIP=$((TOTSKIP + SKPL))
  echo "LAYER $LN: ok=$OKL skip=$SKPL size=$(echo "$layer" | wc -w)"
  if [ -n "$FAILL" ]; then echo "UNCERT-FAIL-LAYER-$LN"; echo "$FAILL"; for F in $(echo "$FAILL" | awk '{print $2}'); do echo "-- $F"; tail -12 "_ci_logs/$(basename "$F" .v).log" 2>/dev/null; done; exit 2; fi
done < _ci_logs/layers.txt

if [ "$((TOTOK + TOTSKIP))" -ne "$NF" ]; then
  echo "UNCERT-FAIL-COUNT tally=$TOTOK+$TOTSKIP expect=$NF"
  exit 2
fi
echo "RECOMP-ALL-GREEN total=$NF ok=$TOTOK skipped=$TOTSKIP layers=$LN"
echo "::endgroup::"

echo "::group::Stage B certify (cert world flat, parallel_chk K=10)"
rm -rf _cert_world && mkdir -p _cert_world
python - <<'PYEOF'
import io, os, shutil
files = []
for ln in io.open('_ci_logs/layers.txt', encoding='utf-8').read().splitlines():
    files += ln.split()
order = []
for f in files:
    b = os.path.basename(f)
    shutil.copy2(f, os.path.join('_cert_world', b))
    vo = f[:-2] + '.vo'
    shutil.copy2(vo, os.path.join('_cert_world', os.path.basename(vo)))
    order.append(b)
with io.open(os.path.join('_cert_world', 'order.txt'), 'w', encoding='utf-8', newline='\n') as fh:
    fh.write('\n'.join(order) + '\n')
print('CERT-WORLD-N=%d' % len(order))
PYEOF
PYTHON="C:/Program Files/Python313/python.exe" CHK_VO_DIR="$HERE/_cert_world" COQCHK="$COQCHK" CHK_JOBS=10 bash _parallel_chk.sh > _ci_logs/chk10.log 2>&1
RC=$?
tail -5 _ci_logs/chk10.log
if [ "$RC" = "0" ] && grep -q "Modules were successfully checked" _ci_logs/chk10.log; then
  echo "COQCHK_ALL_PASS (uncond closure, K=10)"
  exit 0
fi
echo "UNCERT-COQCHK-FAIL rc=$RC"
exit 2
