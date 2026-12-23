#!/usr/bin/env python3
"""Prefix check for the truncated headline mutation control (mutt/maint) on a lean4export NDJSON file.

Usage: prefix_check.py EXPORT.ndjson Target.Name

Added 2026-12-22 after an adversarial review of the mutt/maint controls. Attributing a nanoda rejection of
mutt (= mutated export truncated right after the target record) to the target itself needs:
  1. exactly one declaration record (any kind) in the WHOLE export carries Target.Name, and it is a thm record;
  2. no record before the target line refers to the target (a `const` with the target's name id), so no
     earlier declaration can unfold the mutated proof. A count of all const references in the prefix is printed
     and must be > 0, as a sanity check that the expression key is parsed at all;
  3. the number of declaration records in the prefix, to compare with nanoda's "Checked N declarations" on maint.
Prints "TARGET_LINE=N" (1-based) and "PREFIX_DECLS=N" for the workflow; exit 0 iff 1 and 2 hold.
"""
import json, sys

DECL_KINDS = ("thm", "def", "axiom", "opaque", "quot")

def decl_names(o):
    for k in DECL_KINDS:
        if k in o:
            yield k, o[k]["name"]
    if "inductive" in o:
        d = o["inductive"]
        for k, kind in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
            for v in d.get(k, []):
                yield kind, v["name"]

def const_names(x):
    """All name ids of `const` nodes anywhere inside a JSON value."""
    if isinstance(x, dict):
        for k, v in x.items():
            if k == "const" and isinstance(v, dict) and "name" in v:
                yield v["name"]
            yield from const_names(v)
    elif isinstance(x, list):
        for v in x:
            yield from const_names(v)

def main():
    path, target = sys.argv[1], sys.argv[2]
    names = {0: ""}
    tid = None
    lines = []  # parsed non-name records with their 1-based line numbers
    decls_with_name = []
    with open(path) as f:
        for ln, line in enumerate(f, 1):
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
                if names[o["in"]] == target:
                    if tid is not None:
                        print(f"PREFIX error: two name ids for {target}"); sys.exit(2)
                    tid = o["in"]
                continue
            lines.append((ln, o))
            for kind, nid in decl_names(o):
                if tid is not None and nid == tid:
                    decls_with_name.append((ln, kind))
    if tid is None:
        print(f"PREFIX error: name {target} not in export"); sys.exit(2)
    print(f"PREFIX declaration records named {target}: {decls_with_name}")
    if len(decls_with_name) != 1 or decls_with_name[0][1] != "thm":
        print("PREFIX error: need exactly one declaration record with this name, a thm"); sys.exit(2)
    tl = decls_with_name[0][0]
    nconst = nref = ndecl = 0
    first_ref = None
    for ln, o in lines:
        if ln >= tl:
            break
        ndecl += sum(1 for _ in decl_names(o))
        for nid in const_names(o):
            nconst += 1
            if nid == tid:
                nref += 1
                first_ref = first_ref or ln
    ndecl += 1  # the target record itself (last line of the prefix)
    print(f"TARGET_LINE={tl}")
    print(f"PREFIX_DECLS={ndecl}")
    print(f"PREFIX const refs scanned before target: {nconst} (must be > 0)")
    print(f"PREFIX refs to target before its line: {nref} (must be 0){'' if not first_ref else f'; first at line {first_ref}'}")
    ok = nconst > 0 and nref == 0
    print("PREFIX check:", "OK" if ok else "FAIL")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
