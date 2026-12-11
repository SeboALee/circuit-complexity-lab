"""
Exact minimum circuit size (number of 2-input gates, any binary Boolean gate,
i.e. the B2 basis) for small Boolean functions, via SAT (Kojevnikov-Kulikov-Yaroslavtsev style encoding).

Circuit model: n inputs x_0..x_{n-1}, then g gates numbered n..n+g-1.
Each gate i has two distinct predecessors j<k<i and a 2-input truth table.
The last gate is the output. (Functions that are constants / a single
input / a negated input are handled separately: size 0.)

Inputs: truth table of f as a tuple of 2^n bits, indexed by x as an integer
(bit t of x is input t).
"""
import itertools
from pysat.solvers import Cadical153


def build_cnf(n, f, g, strong_symmetry=False):
    """Build the CNF asking for a circuit with exactly g gates computing f.
    Returns (clauses, sel, ft), or None when the symmetry-breaking rules already rule out
    every circuit of this shape (a gate other than the last has no possible user).
    Used by min_gates_lower_check (solve) and by certify_sizes.py (UNSAT proofs).

    strong_symmetry=True adds two more symmetry-breaking rules. They are used only to make the hardest
    refutations feasible. Each keeps at least one minimum circuit, so UNSAT still means "no circuit
    with exactly g gates (no degenerate, no unused gates)":
      (B) Greedy order. Renumber the non-output gates by the greedy topological order "among the gates
          whose inputs are all placed, place the one with the smallest input pair (j, k)". Then if gate
          i+1 does not read gate i, gate i+1 was already available when gate i was placed, so
          pair(i) <= pair(i+1). The output gate stays last: every other gate is used, so every gate is
          an ancestor of the output, which is therefore available only after all others are placed.
          Renumbering keeps every gate's function and keeps "each non-output gate is used later".
      (A) Normal gates (applied after (B); it changes tables, not pairs). Every non-output gate has
          table value 0 on input (0,0): if t(0,0) = 1, complement the table and let each later gate
          that reads it absorb the negation into its own table (still a non-degenerate 2-input table).
          The output gate is untouched, so the circuit still computes f with the same gate count.
    The rules are checked empirically in certify_sizes.py's self-test (same minimum sizes with and
    without them on all 3-input functions and all 4-input classes of size <= 6)."""
    rows = 2 ** n
    N = n + g
    counter = [0]

    def newvar():
        counter[0] += 1
        return counter[0]

    # x[i][r] value of node i on input row r
    x = [[None] * rows for _ in range(N)]
    clauses = []
    for i in range(n):
        for r in range(rows):
            v = newvar()
            x[i][r] = v
            clauses.append([v] if (r >> i) & 1 else [-v])
    for i in range(n, N):
        for r in range(rows):
            x[i][r] = newvar()

    # selection variables s[i][(j,k)], j<k<i
    sel = {}
    # gate truth table vars f[i][(a,b)] for (a,b) in {0,1}^2
    ft = {}
    for i in range(n, N):
        pairs = [(j, k) for j in range(i) for k in range(j + 1, i)]
        sv = []
        for p in pairs:
            v = newvar()
            sel[(i, p)] = v
            sv.append(v)
        clauses.append(sv)  # at least one
        for a, b in itertools.combinations(sv, 2):  # at most one
            clauses.append([-a, -b])
        for a in (0, 1):
            for b in (0, 1):
                ft[(i, a, b)] = newvar()

    # semantics: if gate i selects (j,k), x[i][r] == ft[i][x[j][r]][x[k][r]]
    for i in range(n, N):
        for (j, k) in [(j, k) for j in range(i) for k in range(j + 1, i)]:
            s = sel[(i, (j, k))]
            for r in range(rows):
                for a in (0, 1):
                    for b in (0, 1):
                        pre = [-s,
                               (-x[j][r] if a else x[j][r]),
                               (-x[k][r] if b else x[k][r])]
                        # then x[i][r] <-> ft
                        clauses.append(pre + [-x[i][r], ft[(i, a, b)]])
                        clauses.append(pre + [x[i][r], -ft[(i, a, b)]])

    # output = last gate
    for r in range(rows):
        clauses.append([x[N - 1][r] if f[r] else -x[N - 1][r]])

    # symmetry breaking: gates must be non-degenerate (use both inputs), exclude trivial tables
    # forbid tables that are constant or depend on one input only
    for i in range(n, N):
        t = lambda a, b: ft[(i, a, b)]
        # not constant 0 / constant 1
        clauses.append([t(0, 0), t(0, 1), t(1, 0), t(1, 1)])
        clauses.append([-t(0, 0), -t(0, 1), -t(1, 0), -t(1, 1)])
        # not depends only on a: t(0,0)==t(0,1) and t(1,0)==t(1,1)
        # forbid by: (t00 != t01) or (t10 != t11)
        d1, d2 = newvar(), newvar()
        # d1 <-> t00 xor t01 (only need d1 -> xor)
        clauses += [[-d1, t(0, 0), t(0, 1)], [-d1, -t(0, 0), -t(0, 1)]]
        clauses += [[-d2, t(1, 0), t(1, 1)], [-d2, -t(1, 0), -t(1, 1)]]
        clauses.append([d1, d2])
        # not depends only on b
        e1, e2 = newvar(), newvar()
        clauses += [[-e1, t(0, 0), t(1, 0)], [-e1, -t(0, 0), -t(1, 0)]]
        clauses += [[-e2, t(0, 1), t(1, 1)], [-e2, -t(0, 1), -t(1, 1)]]
        clauses.append([e1, e2])

    if strong_symmetry:
        # (A) normal non-output gates: table value 0 on input (0, 0)
        for i in range(n, N - 1):
            clauses.append([-ft[(i, 0, 0)]])
        # (B) adjacent non-output gates where the later does not read the earlier: pairs in order
        for i in range(n, N - 2):
            pairs_i = [(j, k) for j in range(i) for k in range(j + 1, i)]
            pairs_next = [(j, k) for j in range(i + 1) for k in range(j + 1, i + 1)]
            for p in pairs_i:
                for q in pairs_next:
                    if i in q:
                        continue          # gate i+1 reads gate i: no constraint
                    if q < p:             # out of order: forbid this combination
                        clauses.append([-sel[(i, p)], -sel[(i + 1, q)]])

    # symmetry: every gate except the last is used by some later gate
    for i in range(n, N - 1):
        users = [sel[(m, p)] for m in range(i + 1, N)
                 for p in [(j, k) for j in range(m) for k in range(j + 1, m)]
                 if i in p]
        if users:
            clauses.append(users)
        else:
            return None

    return clauses, sel, ft


def min_gates_lower_check(n, f, g):
    """Return a circuit (list of gates) with exactly g gates computing f, or None if none exists.
    Each gate: (j, k, table) where table is a 4-tuple t[(a<<1)|b] for inputs (val_j=a, val_k=b)."""
    built = build_cnf(n, f, g)
    if built is None:
        return None
    clauses, sel, ft = built
    N = n + g
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(v for v in solver.get_model() if v > 0)
    circuit = []
    for i in range(n, N):
        pair = next(p for (ii, p), v in sel.items() if ii == i and v in model)
        table = tuple(1 if ft[(i, a, b)] in model else 0 for a in (0, 1) for b in (0, 1))
        circuit.append((pair[0], pair[1], table))
    return circuit


def evaluate(n, circuit):
    """Simulate circuit, return truth table of last gate."""
    rows = 2 ** n
    out = []
    for r in range(rows):
        vals = [(r >> i) & 1 for i in range(n)]
        for (j, k, t) in circuit:
            vals.append(t[(vals[j] << 1) | vals[k]])
        out.append(vals[-1])
    return tuple(out)


def trivial_size0(n, f):
    rows = 2 ** n
    if all(v == 0 for v in f) or all(v == 1 for v in f):
        return True
    for i in range(n):
        lit = tuple((r >> i) & 1 for r in range(rows))
        if f == lit or f == tuple(1 - v for v in lit):
            return True
    return False


def min_size(n, f, max_g=12):
    """Return (size, circuit). size 0 for constants / literals. Exact: smaller sizes proven UNSAT."""
    if trivial_size0(n, f):
        return 0, []
    for g in range(1, max_g + 1):
        c = min_gates_lower_check(n, f, g)
        if c is not None:
            assert evaluate(n, c) == tuple(f), "circuit does not compute f!"
            return g, c
    return None, None
