#!/usr/bin/env bash
# uncond-closure observe lane (L2, hosted ubuntu; continue-on-error upstream).
# Same face and same certification machine as L1: build -> cert world -> parallel_chk K=10.
# coqc/coqchk/rocq resolve from PATH (opam exec wrapper upstream). No thermal guard (cloud).
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE" || { echo UNCERT-PWD-FAIL; exit 20; }
mkdir -p _ci_logs

FILES=$(ls work/*.v tailchain-20261125/*.v tailchain-20261125/p2leaves/*.v s6-20261125/*.v confluence-base-20261125/zero-axiom-leaves/*.v 2>/dev/null | grep -v "/_" | while read -r f; do b=$(basename "$f"); case "$b" in _*|probe_*) ;; *) printf "%s\n" "$f";; esac; done)
NF=$(echo "$FILES" | grep -c .)
echo "UNCERT-SET=$NF"

rm -f _ci_logs/deps.txt _ci_logs/batch_*
echo "$FILES" | split -l 120 - _ci_logs/batch_
for b in _ci_logs/batch_*; do
  coqdep -Q work "" -Q tailchain-20261125 "" -Q confluence-base-20261125/zero-axiom-leaves "" -Q s6-20261125 "" -Q tailchain-20261125/p2leaves "" $(cat "$b") >> _ci_logs/deps.txt 2>>_ci_logs/coqdep.err
done
python3 _topo.py < _ci_logs/deps.txt > _ci_logs/layers.txt 2> _ci_logs/topo.err
if [ "$?" != "0" ]; then echo UNCERT-TOPO-FAIL; head -5 _ci_logs/topo.err; exit 2; fi

cat > _recompile_posix.sh <<ZZEOF
#!/bin/bash
f="\$1"
v="\${f%.v}.vo"
if [ -f "\$v" ]; then echo "SKIP \$f"; exit 0; fi
coqc -native-compiler no -bytecode-compiler yes -q -Q "$HERE/work" "" -Q "$HERE/tailchain-20261125" "" -Q "$HERE/tailchain-20261125/p2leaves" "" -Q "$HERE/confluence-base-20261125/zero-axiom-leaves" "" -Q "$HERE/s6-20261125" "" "\$f" > "_ci_logs/\$(basename "\$f").log" 2>&1
if [ -f "\$v" ]; then echo "OK \$f"; else echo "FAIL \$f"; fi
ZZEOF
chmod +x _recompile_posix.sh

TOTOK=0; TOTSKIP=0; LN=0
while read -r layer; do
  LN=$((LN + 1))
  PASS=$(echo "$layer" | tr " " "\n" | xargs -P "$(nproc)" -I XX bash _recompile_posix.sh XX | sort)
  OKL=$(echo "$PASS" | grep -c "^OK")
  SKPL=$(echo "$PASS" | grep -c "^SKIP")
  FAILL=$(echo "$PASS" | grep "^FAIL" | head -3)
  TOTOK=$((TOTOK + OKL)); TOTSKIP=$((TOTSKIP + SKPL))
  echo "LAYER $LN: ok=$OKL skip=$SKPL size=$(echo "$layer" | wc -w)"
  if [ -n "$FAILL" ]; then echo "UNCERT-FAIL-LAYER-$LN"; echo "$FAILL"; exit 2; fi
done < _ci_logs/layers.txt

if [ "$((TOTOK + TOTSKIP))" -ne "$NF" ]; then
  echo "UNCERT-FAIL-COUNT tally=$TOTOK+$TOTSKIP expect=$NF"
  exit 2
fi
echo "RECOMP-ALL-GREEN total=$NF ok=$TOTOK skipped=$TOTSKIP layers=$LN"

rm -rf _cert_world && mkdir -p _cert_world
python3 - <<'PYEOF'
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
COQCHK="$(command -v coqchk)" CHK_VO_DIR="$HERE/_cert_world" CHK_JOBS=10 bash _parallel_chk.sh > _ci_logs/chk10.log 2>&1
RC=$?
if [ "$RC" = "0" ] && grep -q "Modules were successfully checked" _ci_logs/chk10.log; then
  echo "COQCHK_ALL_PASS (uncond closure, K=10)"
  exit 0
fi
echo "UNCERT-COQCHK-FAIL rc=$RC"
exit 2
