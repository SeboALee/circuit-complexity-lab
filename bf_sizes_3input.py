"""Independent brute-force check of exact B2 circuit size for all 3-input functions.
BFS over sets of computed truth tables (8-bit ints). No SAT involved."""
import itertools, json, sys
n=3; MASK=255
inputs=[sum(((r>>i)&1)<<r for r in range(8)) for i in range(n)]
def apply(t,a,b):
    out=0
    for r in range(8):
        x=(a>>r)&1; y=(b>>r)&1
        if (t>>((x<<1)|y))&1: out|=1<<r
    return out
best={0:0,MASK:0}
for v in inputs: best[v]=0; best[MASK^v]=0
start=frozenset(inputs)
frontier={start}; seen={start}
for size in range(1,8):
    nxt=set()
    for S in frontier:
        L=list(S)
        for a,b in itertools.combinations(L,2):
            for t in range(16):
                f=apply(t,a,b)
                if f in S: continue
                best.setdefault(f,size)
                T=S|{f}
                if T not in seen:
                    seen.add(T); nxt.add(T)
    frontier=nxt
    print(size,len(best),len(frontier),file=sys.stderr)
    if len(best)==256: break
json.dump({str(k):v for k,v in sorted(best.items())},open(sys.argv[1],'w'))
from collections import Counter; print(sorted(Counter(best.values()).items()))
