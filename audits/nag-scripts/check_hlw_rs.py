"""Numeric sanity checks of two of the nine hypotheses of devnag/near-cubic-wires (a17f32b),
as formalized in Statement.lean: HLW06_Theorem8_2 and RS62_Theorem4_eq314.
Floating point; evidence, not a certificate. RS62 part checks x in [563, last prime <= X).
Usage: python3 check_hlw_rs.py NMAX X   (run 2026-12-12 with 45 2000000)."""
import math, sys
import numpy as np

def hlw_lambda(n):
    N = n * n
    idx = lambda x, y: (x % n) * n + (y % n)
    A = np.zeros((N, N))
    for x in range(n):
        for y in range(n):
            u = idx(x, y)
            fwd = [(x + 2*y, y), (x, 2*x + y), (x + 2*y + 1, y), (x, 2*x + y + 1)]
            bwd = [(x - 2*y, y), (x, y - 2*x), (x - 1 - 2*y, y), (x, y - 1 - 2*x)]
            for (a, b) in fwd + bwd:
                A[u, idx(a, b)] += 1
    assert np.allclose(A, A.T)
    ev = np.sort(np.linalg.eigvalsh(A))[::-1]   # lambda1 >= lambda2 >= ...
    assert abs(ev[0] - 8) < 1e-8
    return max(abs(ev[1]), abs(ev[-1]))

bound = 5 * math.sqrt(2)
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
worst = (0, None)
for n in range(2, nmax + 1):
    lam = hlw_lambda(n)
    if lam > worst[0]: worst = (lam, n)
    if lam > bound + 1e-9:
        print(f"HLW VIOLATION n={n} lambda={lam}")
print(f"HLW06: n=2..{nmax}: max lambda = {worst[0]:.6f} at n={worst[1]} (bound 5*sqrt2 = {bound:.6f})")

# RS62 (3.14): x(1 - 1/(2 ln x)) < theta(x) for x >= 563. theta is a right-continuous step
# function and the LHS is increasing, so the binding cases are x -> p^- for each prime p > 563
# (theta = theta(previous prime)), plus x = 563 itself.
X = int(sys.argv[2]) if len(sys.argv) > 2 else 2_000_000
sieve = bytearray([1]) * (X + 1); sieve[0:2] = b"\0\0"
for i in range(2, int(X**0.5) + 1):
    if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
primes = [i for i in range(X + 1) if sieve[i]]
theta = 0.0; min_margin = (float("inf"), None); prev_theta = None
for p in primes:
    if p > 563 and prev_theta is not None:
        x = p  # sup of the interval [prev, p); LHS < its value at p
        lhs = x * (1 - 1 / (2 * math.log(x)))
        m = prev_theta - lhs
        if m < min_margin[0]: min_margin = (m, p)
    theta += math.log(p)
    prev_theta = theta
lhs563 = 563 * (1 - 1 / (2 * math.log(563)))
th563 = sum(math.log(p) for p in primes if p <= 563)
print(f"RS62: x=563: theta-lhs = {th563 - lhs563:.4f}; over x in [563,{X}] min margin "
      f"theta(x)-lhs(x) >= {min_margin[0]:.4f} (near p={min_margin[1]})")
