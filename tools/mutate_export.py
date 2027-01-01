#!/usr/bin/env python3
"""Targeted mutation control for a lean4export NDJSON file (format v3.1.0, lean4export format_ndjson.md).

Usage: mutate_export.py IN.ndjson OUT.ndjson Target.Name Donor.Name
       mutate_export.py IN.ndjson OUT.ndjson Target.Name auto

With Donor.Name = "auto" (added 2026-12-20) the donor is the nearest thm record BEFORE the target that has the
same levelParams and a different type and value id (typically a Mathlib or project lemma), so the target can be
mutated even when it is the only or the earliest audited theorem. Candidates whose last name component equals
the target's are skipped (likely restatements; added 2026-12-25). If the target's proof term IS a constant (possibly
under mdata), that constant is skipped as a donor (added 2026-12-31): Ni run 52908890558 auto-picked
PrimeCountMachine.primeCounting_TM_all_inputs for PrimeIndependent.primeCounting_time, whose source proof is literally
`:= PrimeAlgorithm.PrimeCountMachine.primeCounting_TM_all_inputs`; that donor's type is then def-eq to the target's
(the original typechecks), so by proof irrelevance nanoda rightly ACCEPTED the "mutation" (no control).
Prints "MUTATE auto skip: ... (the target's proof is this constant)". Deliberately narrow (reviewer 2026-12-31): skipping
every constant referenced in the proof would also drop donors that did work (sumPrimes_eq, primeFinding_TM_all_inputs).

Writes OUT = IN with exactly one line changed: the "thm" record of Target.Name gets the "value" (proof term id)
of the "thm" record of Donor.Name. The two theorems must have different "type" ids. A sound checker that really
checks the target record must then reject OUT (the donor proof proves the donor's statement, not the target's).
Exit 0 iff the mutation was written; prints "MUTATE ..." lines.

Why (added 2026-12-18): a nanoda pass plus "the theorem record is in the export" (export_coverage.py) still does
not show that nanoda type-checks that record's value; the generic planted-false control (NegA.bad) is a separate
file. This control targets the audited theorem inside the audited export.
"""
import json, sys

def scan(path, wanted, auto_for=None):
    """Return {name: (line, thm)} for wanted names. If auto_for is a target name, also return under key
    "auto" every earlier-line thm candidate as a list [(line, name, thm)] (records before the target only)."""
    names = {0: ""}
    recs = {}  # full name -> (line number, thm dict)
    cands = []
    exprs = {}  # auto mode only: expr id -> ("const", name id) or ("mdata", inner expr id); other kinds not stored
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
            if "ie" in o:
                if auto_for is not None and auto_for not in recs:
                    if "const" in o:
                        exprs[o["ie"]] = ("const", o["const"]["name"])
                    elif "mdata" in o:
                        exprs[o["ie"]] = ("mdata", o["mdata"]["expr"])
                continue
            if "thm" in o:
                nm = names.get(o["thm"]["name"])
                if auto_for is not None and auto_for not in recs and nm != auto_for:
                    cands.append((ln, nm, o["thm"]))
                if nm in wanted:
                    if nm in recs:
                        print(f"MUTATE error: two thm records for {nm}"); sys.exit(2)
                    recs[nm] = (ln, o["thm"])
    if auto_for is not None:
        recs["auto"] = cands
        recs["exprs"] = exprs
    return recs

def head_const(exprs, e):
    """Name id if expr e is a const (after stripping mdata), else None."""
    for _ in range(1000):
        k = exprs.get(e)
        if k is None:
            return None
        if k[0] == "const":
            return k[1]
        e = k[1]
    return None

def main():
    src, dst, target, donor = sys.argv[1:5]
    if target == donor:
        print("MUTATE error: target == donor"); sys.exit(2)
    if donor == "auto":
        recs = scan(src, {target}, auto_for=target)
        if target not in recs:
            print(f"MUTATE error: no thm record for {target}"); sys.exit(2)
        t = recs[target][1]
        alias = head_const(recs["exprs"], t["value"])
        print(f"MUTATE target proof is a bare constant: {'yes, name id ' + str(alias) if alias is not None else 'no'}")
        pick = None
        for ln, nm, d in reversed(recs["auto"]):
            if nm is None or "?" in nm.split("."):
                continue  # reviewer 2026-12-20: unresolved name -> log would be wrong; skip
            if nm.split(".")[-1] == target.split(".")[-1]:
                # 2026-12-25 (VP≠VNP run 51735554278): the nearest donor was OAI.Computability.VPVNP.vp_ne_vnp, the
                # theorem the target Standalone.vp_ne_vnp restates (that run hit the job time limit ~3.4 min into
                # muta, before the target; reviewer 2026-12-25). Precaution: a restatement donor may have a type defeq
                # to the target's (muta ACCEPTED, no control) or costly to compare, so skip same-final-name lemmas.
                print(f"MUTATE auto skip: {nm} (same final name component as the target)")
                continue
            if alias is not None and d["name"] == alias:
                print(f"MUTATE auto skip: {nm} (the target's proof is this constant)")
                continue
            if d.get("levelParams") == t.get("levelParams") and d["type"] != t["type"] and d["value"] != t["value"]:
                pick = (ln, nm, d); break
        if pick is None:
            print("MUTATE error: auto found no earlier thm with same levelParams and different type"); sys.exit(2)
        donor = pick[1]
        recs[donor] = (pick[0], pick[2])
        print(f"MUTATE auto donor: {donor} (line {pick[0] + 1})")
    else:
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
