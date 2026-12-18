#!/usr/bin/env python3
"""Record-level coverage check of a lean4export NDJSON file (format per lean4export format_ndjson.md).

Usage: export_coverage.py EXPORT.ndjson Full.Name1 Full.Name2 ...
For each requested full name, prints which declaration record kinds (thm/def/axiom/opaque/quot/
inductive type/ctor/rec) carry that exact full name, e.g. "RECORD Foo.bar: thm". Prints
"RECORD Foo.bar: MISSING" if no record has it. Exit 0 iff every name has a thm or def record.
Added 2026-12-17 after an adversarial reviewer noted that grepping a name string does not show that the
theorem itself (rather than e.g. a helper `Foo.bar.proof_1`) was exported.
"""
import json, sys

def main():
    path, wanted = sys.argv[1], sys.argv[2:]
    names = {0: ""}          # name id -> full dotted name (0 = anonymous)
    found = {w: [] for w in wanted}
    wanted_set = set(wanted)
    nrec = 0
    def full(i):
        return names.get(i)
    def note(kind, nid):
        nm = full(nid)
        if nm in wanted_set:
            found[nm].append(kind)
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            o = json.loads(line)
            if "in" in o:
                if "str" in o:
                    p = names.get(o["str"]["pre"], "?")
                    names[o["in"]] = (p + "." if p else "") + o["str"]["str"]
                elif "num" in o:
                    p = names.get(o["num"]["pre"], "?")
                    names[o["in"]] = (p + "." if p else "") + str(o["num"]["i"])
                continue
            for k in ("thm", "def", "axiom", "opaque", "quot"):
                if k in o:
                    nrec += 1; note(k, o[k]["name"])
            if "inductive" in o:
                d = o["inductive"]
                for k, kind in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
                    for v in d.get(k, []):
                        nrec += 1; note(kind, v["name"])
    print(f"RECORD scan: {len(names)} names, {nrec} declaration records")
    ok = True
    for w in wanted:
        kinds = found[w]
        print(f"RECORD {w}: {', '.join(kinds) if kinds else 'MISSING'}")
        if not any(k in ("thm", "def") for k in kinds):
            ok = False
    print("RECORD coverage:", "OK" if ok else "FAIL")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
