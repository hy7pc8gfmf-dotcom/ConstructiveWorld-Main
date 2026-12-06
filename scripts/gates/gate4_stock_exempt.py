"""gate4_stock_exempt.py -- stock-file exemption pass for the Main-repo gate4.

Policy (20261206 desk ruling, whitepaper section-0 doctrine "stock exempt /
new-comers enforced" extended to comment faces): the ~1000-module-generation
stock carries legacy comment debt that the Set migration will clean; gate4 on
Main enforces the born-clean comment discipline on NEWLY ADDED modules only.

Reads the gate4_report.json produced by gate4_comment_guard.py, downgrades
every hard violation committed on a STOCK file (listed in
gate4_stock_manifest.json, generated from the last all-green main baseline)
to the stock_exempt ledger, and re-verdicts:

  exit 0  -- clean after exemption (stock findings remain visible in the
             report under stock_exempt, never deleted)
  exit 1  -- at least one NON-stock (new) file still carries hard violations
             (born-clean red; the report names them)

Usage:
  python gate4_stock_exempt.py --report gate4_report.json \
      --manifest scripts/gates/gate4_stock_manifest.json
"""
import argparse
import json
import sys


def norm(p):
    return (p or "").replace("\\", "/").lower()


def collect_entries(obj):
    """Walk the report generically: every dict carrying verdict+hard is a file entry."""
    found = []

    def rec(o):
        if isinstance(o, dict):
            if isinstance(o.get("verdict"), str) and "hard" in o:
                found.append(o)
            for v in o.values():
                rec(v)
        elif isinstance(o, list):
            for v in o:
                rec(v)

    rec(obj)
    return found


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--report", required=True)
    ap.add_argument("--manifest", required=True)
    a = ap.parse_args()

    man = json.load(open(a.manifest, encoding="utf-8"))
    stock = set(norm(p) for p in man.get("files", []))
    base = norm(man.get("generated_from", "").split()[0]) if man.get("generated_from") else ""

    doc = json.load(open(a.report, encoding="utf-8"))
    entries = collect_entries(doc)

    exempted_files = 0
    exempted_items = 0
    new_reds = []
    for e in entries:
        fp = norm(e.get("file") or e.get("path") or "")
        stem = fp.split("/")[-1]
        is_stock = fp in stock or stem in stock or any(fp.endswith("/" + s) for s in ())
        # manifest stores repo-root-relative paths; match on full norm path or basename
        is_stock = fp in stock or any(fp.endswith("/" + s) for s in stock) or stem in {
            s.split("/")[-1] for s in stock
        }
        hard = e.get("hard") or []
        if hard and is_stock:
            se = e.setdefault("stock_exempt", [])
            se.extend(hard)
            e["hard"] = []
            exempted_files += 1
            exempted_items += len(se)
        elif hard and not is_stock:
            new_reds.append((e.get("file") or e.get("path") or "?", len(hard)))
        if hard:
            e["verdict"] = "FAIL"
        elif e.get("review"):
            e["verdict"] = "REVIEW"
        else:
            e["verdict"] = "PASS"

    json.dump(doc, open(a.report, "w", encoding="utf-8"), ensure_ascii=False, indent=1)

    if new_reds:
        print("GATE4-STOCK-EXEMPT: %d stock finding(s) downgraded; %d NEW-file hard violation(s) remain -- red"
              % (exempted_items, len(new_reds)))
        for f, n in new_reds:
            print("  NEW-RED: %s (%d hard)" % (f, n))
        sys.exit(1)
    print("GATE4-STOCK-EXEMPT: %d stock finding(s) on %d stock file(s) downgraded to review ledger "
          "(Set-migration cleanup deferred); zero new-file violations -- clean"
          % (exempted_items, exempted_files))
    sys.exit(0)


if __name__ == "__main__":
    main()
