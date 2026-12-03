# -*- coding: utf-8 -*-
# Topological layering for the sandbox full-tree recompile.
# stdin: coqdep dependency output (one makefile-style line per module, possibly several lines per
# batch invocation). stdout: layers, one line per layer, space-separated .v paths (LF-forced at
# the byte level: on Windows the text-mode layer writes CR-translated every line and the trailing
# CR then breaks the last filename of every layer).
# Edges: a module depends on the .v sources of the .vo/.v files named in its deps.
import io, re, sys, json

lines = sys.stdin.buffer.read().decode("utf-8", "replace").replace("\r\n", "\n").split("\n")
deps = {}   # .v path -> set of .v paths it requires
allmod = set()
for ln in lines:
    if ":" not in ln:
        continue
    lhs, rhs = ln.split(":", 1)
    m = re.match(r"(\S+)\.vo", lhs)
    if not m:
        continue
    tgt = m.group(1) + ".v"
    allmod.add(tgt)
    s = deps.setdefault(tgt, set())
    for tok in rhs.split():
        t = tok.replace("\\:", ":")
        if t.endswith(".v"):
            s.add(t)
        elif t.endswith(".vo"):
            s.add(t[:-3] + ".v")

# keep only edges inside the compile set
for k in deps:
    deps[k] = {d for d in deps[k] if d in allmod or d == k}
    deps[k].discard(k)

remaining = {m for m in allmod}
placed = set()
layers = []
guard = 0
while remaining and guard < 500:
    guard += 1
    layer = sorted(m for m in remaining if all(d in placed for d in deps.get(m, set())))
    if not layer:
        sys.stderr.write("CYCLE-OR-MISSING: " + json.dumps(sorted(remaining)[:10]) + "\n")
        sys.exit(2)
    layers.append(layer)
    placed.update(layer)
    remaining.difference_update(layer)

out = io.TextIOWrapper(sys.stdout.buffer, newline="\n", encoding="utf-8")
for layer in layers:
    out.write(" ".join(layer) + "\n")
out.flush()
sys.stderr.write("TOTAL=%d LAYERS=%d\n" % (len(allmod), len(layers)))
