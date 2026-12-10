# Triage: Ding, Width Lower Bounds for Bounded Constant Derivatives on 2CNF

Status: **TRIAGED, DEFERRED** (2026-12-09)

- Repo: github.com/dch-and-Elara/some-research-inspired-by-openais-eth-preprint @ b0e5a51b,
  folder `2cnf-constant-derivatives`, Lean v4.24.0, Mathlib f897ebcf.
- Claim: a doubly exponential width lower bound for "bounded constant derivatives" (is there a
  nonempty set of ≤ K variables on which the parity of satisfying completions is constant) on
  restricted 2CNF classes, **conditional on NP ⊄ SUBEXP**, plus polynomial-time algorithms for
  read-two inputs. Not a circuit lower bound and not unconditional.
- Formal artifact: 960 Lean files in two separate lanes ("hard": 803 modules, "readtwo": 156) that
  must not share a LEAN_PATH because some module names clash with different contents. Built by the
  author's own `scripts/replay.py`, not by `lake build`. Our generic workflow does not fit; an
  outside replay would need a custom per-lane workflow.
- The author already ships a clean replay and a declaration-level axiom audit (`audit_stored.py`).

Why deferred: conditional result on a niche problem, unusual build, and the author's own audit
already covers axioms. Lower value per CI hour than the other candidates. Revisit only if the
queue is empty. If revisited: run each lane in its own job, then leanchecker --fresh + nanoda on
the endpoint theorems (PaperMeasuredFinal, ExpectHardV2, PathFibonacci, ExpectReadTwoV2), and read
how NP ⊄ SUBEXP is stated as a hypothesis (the formal form of that assumption is the main
faithfulness risk).
