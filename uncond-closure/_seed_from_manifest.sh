#!/usr/bin/env bash
# seed trust cache for the uncond-closure CI lane (three-shortcut #1).
# Copies .vo bodies from the desk-side single-era trust cache into the checkout
# tree, gated per file by the committed _seed93_manifest.json source digests.
#   manifest absent         -> UNCERT-SEED-ABSENT, cold build path (exit 0)
#   cache dir absent        -> UNCERT-SEED-CACHE-ABSENT, cold build path (exit 0)
#   cache present, ok=0     -> fail-loud exit 2 (run#6 precedent: a silently
#                              failed seed burned 8.3h of cold rebuild)
# Echo contract: UNCERT-SEED: manifest=N seeded_valid=M drifted=D poisoned=P
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE" || { echo UNCERT-PWD-FAIL; exit 20; }
CACHE="${UNCOND_CACHE_DIR:-D:/ComplexAnalysis/attn/uncond-close-20261129/_cert_world}"
MANIFEST="_seed93_manifest.json"
PYTHON="D:/Program Files/Python313/python.exe"

[ -f "$MANIFEST" ] || { echo "UNCERT-SEED-ABSENT (cold build path)"; exit 0; }
[ -d "$CACHE" ] || { echo "UNCERT-SEED-CACHE-ABSENT (cold build path)"; exit 0; }

"$PYTHON" - "$CACHE" <<'PYEOF'
import hashlib, json, os, shutil, sys
cache = sys.argv[1]
man = json.load(open('_seed93_manifest.json', encoding='utf-8'))
ok = miss = bad = 0
for name, e in man.items():
    v_dst = e['path'].replace('/', os.sep)
    if not os.path.isfile(v_dst):
        miss += 1
        continue
    h = hashlib.sha256(open(v_dst, 'rb').read()).hexdigest()
    if h != e['v_sha256']:
        print('SEED-DRIFT', v_dst)
        miss += 1
        continue
    vo_src = os.path.join(cache, name + '.vo')
    if not os.path.isfile(vo_src):
        miss += 1
        continue
    hv = hashlib.sha256(open(vo_src, 'rb').read()).hexdigest()
    if hv != e['vo_sha256']:
        print('SEED-VO-POISON', vo_src)
        bad += 1
        continue
    shutil.copyfile(vo_src, v_dst[:-2] + '.vo')
    ok += 1
print('UNCERT-SEED: manifest=%d seeded_valid=%d drifted=%d poisoned=%d' % (len(man), ok, miss, bad))
sys.exit(2 if (bad or ok == 0) else 0)
PYEOF
rc=$?
[ "$rc" = "0" ] || { echo "UNCERT-SEED-FAIL rc=$rc (fail-loud, no silent cold rebuild)"; exit 2; }
exit 0
