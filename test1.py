import time
from circuit_sat import min_size
def tt(n, fn): return tuple(int(fn([(r>>i)&1 for i in range(n)])) for r in range(2**n))
tests = {
 "XOR2": (2, lambda x: x[0]^x[1], 1),
 "AND3": (3, lambda x: x[0]&x[1]&x[2], 2),
 "PAR3": (3, lambda x: x[0]^x[1]^x[2], 2),
 "MAJ3": (3, lambda x: sum(x)>=2, 4),
 "PAR4": (4, lambda x: sum(x)%2, 3),
}
for name,(n,fn,known) in tests.items():
    t=time.time(); s,c=min_size(n, tt(n,fn), max_g=11)
    print(name, "size", s, "expected", known, f"{time.time()-t:.1f}s")
