#!/usr/bin/env python3
"""Targeted mutation control for a lean4export NDJSON file (format v3.1.0, lean4export format_ndjson.md).

Usage: mutate_export.py IN.ndjson OUT.ndjson Target.Name Donor.Name

Writes OUT = IN with exactly one line changed: the "thm" record of Target.Name gets the "value" (proof term id)
of the "thm" record of Donor.Name. The two theorems must have different "type" ids. A sound checker that really
checks the target record must then reject OUT (the donor proof proves the donor's statement, not the target's).
Exit 0 iff the mutation was written; prints "MUTATE ..." lines.

Why (added 2026-12-18): a nanoda pass plus "the theorem record is in the export" (export_coverage.py) still does
not show that nanoda type-checks that record's value; the generic planted-false control (NegA.bad) is a separate
file. This control targets the audited theorem inside the audited export.
"""
import json, sys

def scan(path, wanted):
    names = {0: ""}
    recs = {}  # full name -> (line number, thm dict)
    with open(path) as f:
        for ln, line in enumerate(f):
            s = line.strip()
            if not s:
                continue
            o = json.loads(s)
            if "in" in o:
                if "str" in o:
                    p = names.get(o["str"]["pre"], "?")
                    names[o["in"]] = (p + "." if p else "") + o["str"]["str"]
                elif "num" in o:
                    p = names.get(o["num"]["pre"], "?")
                    names[o["in"]] = (p + "." if p else "") + str(o["num"]["i"])
                continue
            if "thm" in o:
                nm = names.get(o["thm"]["name"])
                if nm in wanted:
                    if nm in recs:
                        print(f"MUTATE error: two thm records for {nm}"); sys.exit(2)
                    recs[nm] = (ln, o["thm"])
    return recs

def main():
    src, dst, target, donor = sys.argv[1:5]
    if target == donor:
        print("MUTATE error: target == donor"); sys.exit(2)
    recs = scan(src, {target, donor})
    for nm in (target, donor):
        if nm not in recs:
            print(f"MUTATE error: no thm record for {nm}"); sys.exit(2)
    tln, t = recs[target]
    dln, d = recs[donor]
    # Reviewer H3 (2026-12-18): avoid rejections for unrelated reasons.
    if dln > tln:
        print(f"MUTATE error: donor record (line {dln + 1}) after target (line {tln + 1}); its proof term may be "
              "undefined at the target. Swap target and donor."); sys.exit(2)
    if t.get("levelParams") != d.get("levelParams"):
        print("MUTATE error: different levelParams; rejection could be a universe error, not a type mismatch")
        sys.exit(2)
    if t["type"] == d["type"]:
        print("MUTATE error: same type id; mutation would not be detectable"); sys.exit(2)
    if t["value"] == d["value"]:
        print("MUTATE error: same value id"); sys.exit(2)
    print(f"MUTATE {target}: line {tln + 1}, value {t['value']} -> {d['value']} (donor {donor}); "
          f"types {t['type']} vs {d['type']}; donor line {dln + 1}")
    changed = 0
    with open(src) as f, open(dst, "w") as g:
        for ln, line in enumerate(f):
            if ln == tln:
                o = json.loads(line)
                o["thm"]["value"] = d["value"]
                g.write(json.dumps(o, separators=(",", ":")) + "\n")
                changed += 1
            else:
                g.write(line)
    with open(src) as f, open(dst) as g:
        diff = sum(1 for a, b in zip(f, g) if a != b)
    print(f"MUTATE written: {dst}, lines changed: {changed}, lines differing on re-read: {diff}")
    changed = changed if diff == 1 else 0
    sys.exit(0 if changed == 1 else 2)

if __name__ == "__main__":
    main()
