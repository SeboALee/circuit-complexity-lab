"""
Independent SAT check of the "edge function" circuit-size claims from the Brilliant / OpenGoat
P vs NP project (note https://pequalnp.com/papers/note-1, Lean L104 / L105 / L106 / L112,
repo open-goat/pequalnp-proofs).

Edge function of a graph G on n vertices:
    f_G(x) = 1  iff  some edge {i, j} of G has x_i = x_j = 1.

Circuit model (matches their Lean definitions `FanInTwo` / `HasCircuitSize` /
`PEqualNP.CircuitLowerBounds.Circuit`):
    - gates are AND (2 inputs), OR (2 inputs) or NOT (1 input);
    - EVERY gate counts toward the size, NOT gates included; inputs are free;
    - unbounded fan-out.
Their Lean model also allows AND/OR with 0 or 1 input (constants / copies) and repeated inputs.
For a non-constant function those never make a circuit smaller (a copy can be bypassed,
a constant can be propagated away), so a minimum-size circuit uses only the three gate kinds
encoded below. We output the LAST gate; any minimum circuit can be trimmed so that holds.

Claims checked:
    L104 (lower bound) + L105 (upper bound): for a forest G with at least one edge,
        minimum size = |E| + tau(G) - 1, where tau = vertex cover number.
    L106: cycle C_n, n >= 5: minimum size = n + ceil(n/2) - 1.
    L112: 4-cycle: minimum size = 3.

Method: for each graph, find the smallest g such that a g-gate circuit exists (SAT), so the
reported minimum comes with an UNSAT result for g - 1 gates. Every circuit found is
re-simulated on all 2^n inputs.
"""
import itertools
import sys
import time

from pysat.solvers import Cadical153

AND, OR, NOT_FIRST, NOT_SECOND = 0, 1, 2, 3
OP_NAMES = {AND: "AND", OR: "OR", NOT_FIRST: "NOT(first)", NOT_SECOND: "NOT(second)"}


def edge_function_table(n, edges):
    table = []
    for row in range(2 ** n):
        bits = [(row >> i) & 1 for i in range(n)]
        value = 0
        for (i, j) in edges:
            if bits[i] and bits[j]:
                value = 1
        table.append(value)
    return tuple(table)


def vertex_cover_number(n, edges):
    for size in range(0, n + 1):
        for cover in itertools.combinations(range(n), size):
            cover_set = set(cover)
            if all(i in cover_set or j in cover_set for (i, j) in edges):
                return size
    return n


def find_circuit(n, target_table, gate_count):
    """Return a list of gates (op, j, k) with exactly gate_count gates computing the target,
    or None if the SAT solver proves none exists."""
    rows = 2 ** n
    total_nodes = n + gate_count
    variable_counter = [0]

    def new_variable():
        variable_counter[0] += 1
        return variable_counter[0]

    clauses = []
    value = [[None] * rows for _ in range(total_nodes)]
    for node in range(total_nodes):
        for row in range(rows):
            value[node][row] = new_variable()
    for i in range(n):
        for row in range(rows):
            bit = (row >> i) & 1
            clauses.append([value[i][row]] if bit else [-value[i][row]])

    selection = {}
    operation = {}
    for gate in range(n, total_nodes):
        pairs = [(j, k) for j in range(gate) for k in range(j + 1, gate)]
        if not pairs:
            return None
        selection_variables = []
        for pair in pairs:
            variable = new_variable()
            selection[(gate, pair)] = variable
            selection_variables.append(variable)
        clauses.append(selection_variables)
        for a, b in itertools.combinations(selection_variables, 2):
            clauses.append([-a, -b])
        operation_variables = []
        for op in (AND, OR, NOT_FIRST, NOT_SECOND):
            variable = new_variable()
            operation[(gate, op)] = variable
            operation_variables.append(variable)
        clauses.append(operation_variables)
        for a, b in itertools.combinations(operation_variables, 2):
            clauses.append([-a, -b])

        for (j, k) in pairs:
            s = selection[(gate, (j, k))]
            for row in range(rows):
                out = value[gate][row]
                vj = value[j][row]
                vk = value[k][row]
                # AND: out <-> vj & vk
                o = operation[(gate, AND)]
                clauses.append([-s, -o, -out, vj])
                clauses.append([-s, -o, -out, vk])
                clauses.append([-s, -o, out, -vj, -vk])
                # OR: out <-> vj | vk
                o = operation[(gate, OR)]
                clauses.append([-s, -o, out, -vj])
                clauses.append([-s, -o, out, -vk])
                clauses.append([-s, -o, -out, vj, vk])
                # NOT of the first wire
                o = operation[(gate, NOT_FIRST)]
                clauses.append([-s, -o, out, vj])
                clauses.append([-s, -o, -out, -vj])
                # NOT of the second wire
                o = operation[(gate, NOT_SECOND)]
                clauses.append([-s, -o, out, vk])
                clauses.append([-s, -o, -out, -vk])

    last = total_nodes - 1
    for row in range(rows):
        clauses.append([value[last][row]] if target_table[row] else [-value[last][row]])

    # Every gate except the last must feed a later gate (true of some minimum circuit).
    for gate in range(n, total_nodes - 1):
        users = []
        for later in range(gate + 1, total_nodes):
            for j in range(later):
                for k in range(j + 1, later):
                    if gate in (j, k):
                        users.append(selection[(later, (j, k))])
        clauses.append(users)

    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(v for v in solver.get_model() if v > 0)

    circuit = []
    for gate in range(n, total_nodes):
        pair = next(p for (g, p), v in selection.items() if g == gate and v in model)
        op = next(o for o in (AND, OR, NOT_FIRST, NOT_SECOND) if operation[(gate, o)] in model)
        circuit.append((op, pair[0], pair[1]))
    return circuit


def simulate(n, circuit):
    outputs = []
    for row in range(2 ** n):
        wires = [(row >> i) & 1 for i in range(n)]
        for (op, j, k) in circuit:
            if op == AND:
                wires.append(wires[j] & wires[k])
            elif op == OR:
                wires.append(wires[j] | wires[k])
            elif op == NOT_FIRST:
                wires.append(1 - wires[j])
            else:
                wires.append(1 - wires[k])
        outputs.append(wires[-1])
    return tuple(outputs)


def minimum_size(n, edges, max_gates=20):
    table = edge_function_table(n, edges)
    for gate_count in range(1, max_gates + 1):
        circuit = find_circuit(n, table, gate_count)
        if circuit is not None:
            assert simulate(n, circuit) == table, "found circuit does not compute f_G"
            return gate_count, circuit
    return None, None


def canonical_form(n, edges):
    best = None
    for permutation in itertools.permutations(range(n)):
        relabelled = tuple(sorted(tuple(sorted((permutation[i], permutation[j]))) for (i, j) in edges))
        if best is None or relabelled < best:
            best = relabelled
    return best


def is_forest(n, edges):
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for (i, j) in edges:
        ri, rj = find(i), find(j)
        if ri == rj:
            return False
        parent[ri] = rj
    return True


def all_forests(n):
    """All non-isomorphic forests on n labelled-up-to-isomorphism vertices with >= 1 edge."""
    possible_edges = list(itertools.combinations(range(n), 2))
    seen = set()
    forests = []
    for edge_count in range(1, n):
        for edges in itertools.combinations(possible_edges, edge_count):
            if not is_forest(n, edges):
                continue
            canonical = canonical_form(n, edges)
            if canonical in seen:
                continue
            seen.add(canonical)
            forests.append(canonical)
    return forests


def main():
    max_vertices = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    print("vertices,edges,tau,claimed_min,sat_min,match,seconds,edge_list")
    mismatches = 0
    checked = 0
    for n in range(2, max_vertices + 1):
        for edges in all_forests(n):
            tau = vertex_cover_number(n, edges)
            claimed = len(edges) + tau - 1
            start = time.time()
            found, circuit = minimum_size(n, edges)
            elapsed = time.time() - start
            match = found == claimed
            if not match:
                mismatches += 1
            checked += 1
            print(f"{n},{len(edges)},{tau},{claimed},{found},{match},{elapsed:.1f},\"{list(edges)}\"", flush=True)
    print(f"# forests checked: {checked}, mismatches: {mismatches}")

    print("# cycles")
    print("cycle_n,claimed_min,sat_min,match,seconds")
    for n in range(4, min(max_vertices, 7) + 1):
        edges = [(i, (i + 1) % n) for i in range(n)]
        edges = [tuple(sorted(e)) for e in edges]
        claimed = 3 if n == 4 else n + (n + 1) // 2 - 1
        start = time.time()
        found, circuit = minimum_size(n, edges)
        print(f"{n},{claimed},{found},{found == claimed},{time.time() - start:.1f}", flush=True)


if __name__ == "__main__":
    main()
