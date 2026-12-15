#!/usr/bin/env python3
"""Finite check for ideas/08, Lemma L1 (SYM gate -> B2 circuit of linear size).

Construction for one symmetric gate g(x_1..x_k) = h(x_1+...+x_k):
  1. Hamming weight by a carry-save adder network: repeatedly take three bits of the
     same weight and replace them by a full adder (5 B2 gates: sum = a^b^c, carry =
     (a&b)|(c&(a^b))), or two bits of the same weight by a half adder (2 gates).
     Each full adder removes one bit; half adders remove none but occur <= once per column.
  2. h applied to the m = bitlength(k) output bits by a multiplexer tree over the
     truth table of h on {0..2^m-1} (entries beyond k are don't-care, set to 0).
     A mux (s ? a : b) = (s & a) | (b & ~s) is 3 B2 gates (b & ~s is one B2 gate).
     The tree has 2^m - 1 <= 2k+1 muxes; constant leaves are free (B2 allows
     constants via x&~x, counted here as 1 gate each if used).
Claimed bound checked here: gates(k) <= 11k + 5 (actual bound 5k + 3(2k-1) + 2 = 11k - 1;
full adders = k - F, half adders <= F one per column, F = bits left, so adders cost <= 5k).

This script builds the circuit as an explicit gate list and verifies it by exhaustive
evaluation on all 2^k inputs, for every symmetric function when k <= 7 (2^(k+1)
functions) and for 200 random symmetric functions for 8 <= k <= 14.
Evidence for the general lemma, which is proved by the induction in ideas/08; this is
not a certificate for all k.
"""
import itertools, random, sys

def build(k, h):
    """Return (gates, out) where gates is a list of (op, i, j) over wire ids.
    Wires 0..k-1 are inputs. op in {'xor','and','or','andnot','const0','const1'}."""
    gates = []
    def g(op, i=None, j=None):
        gates.append((op, i, j)); return k + len(gates) - 1
    cols = {0: list(range(k))}  # weight -> list of wires
    w = 0
    while w in cols:
        bits = cols[w]
        while len(bits) >= 3:
            a, b, c = bits.pop(), bits.pop(), bits.pop()
            ab = g('xor', a, b); s = g('xor', ab, c)
            t1 = g('and', a, b); t2 = g('and', c, ab); cy = g('or', t1, t2)
            bits.append(s); cols.setdefault(w + 1, []).append(cy)
        if len(bits) == 2:
            a, b = bits.pop(), bits.pop()
            s = g('xor', a, b); cy = g('and', a, b)
            bits.append(s); cols.setdefault(w + 1, []).append(cy)
        w += 1
    m = max(1, k.bit_length())
    sel = []
    for i in range(m):
        sel.append(cols[i][0] if i in cols and cols[i] else None)
    # truth table over count values 0..2^m-1
    table = [h[v] if v <= k else 0 for v in range(2 ** m)]
    consts = {}
    def const(v):
        if v not in consts:
            consts[v] = g('const1' if v else 'const0')
        return consts[v]
    # leaves: Python-level constant folding is NOT used; we build the full tree so the
    # count is an honest upper bound. Leaves are constants (shared, <= 2 gates).
    level = [('c', v) for v in table]
    for i in range(m):  # select bit i (LSB first)
        s = sel[i]
        nxt = []
        for p in range(0, len(level), 2):
            lo, hi = level[p], level[p + 1]
            wl = const(lo[1]) if lo[0] == 'c' else lo[1]
            wh = const(hi[1]) if hi[0] == 'c' else hi[1]
            if s is None:  # bit never set: always 0
                nxt.append(('w', wl)); continue
            t1 = g('and', s, wh); t2 = g('andnot', wl, s); o = g('or', t1, t2)
            nxt.append(('w', o))
        level = nxt
    out = level[0]
    out = const(out[1]) if out[0] == 'c' else out[1]
    return gates, out

def evaluate(k, gates, out, x):
    val = list(x)
    for op, i, j in gates:
        if op == 'xor': val.append(val[i] ^ val[j])
        elif op == 'and': val.append(val[i] & val[j])
        elif op == 'or': val.append(val[i] | val[j])
        elif op == 'andnot': val.append(val[i] & (1 - val[j]))
        elif op == 'const0': val.append(0)
        elif op == 'const1': val.append(1)
    return val[out]

def check(k, h):
    gates, out = build(k, h)
    assert len(gates) <= 11 * k + 5, (k, len(gates))
    for x in itertools.product((0, 1), repeat=k):
        assert evaluate(k, gates, out, x) == h[sum(x)], (k, h, x)
    return len(gates)

def main():
    random.seed(20261214)
    worst = {}
    for k in range(1, 8):
        for bits in itertools.product((0, 1), repeat=k + 1):
            n = check(k, list(bits)); worst[k] = max(worst.get(k, 0), n)
        print(f"k={k}: all {2**(k+1)} symmetric functions OK, max gates {worst[k]} <= {11*k+5}")
    for k in range(8, 15):
        for _ in range(200):
            h = [random.randint(0, 1) for _ in range(k + 1)]
            n = check(k, h); worst[k] = max(worst.get(k, 0), n)
        print(f"k={k}: 200 random symmetric functions OK, max gates {worst[k]} <= {11*k+5}")
    print("ALL CHECKS PASSED")

if __name__ == '__main__':
    main()
