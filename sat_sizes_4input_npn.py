"""Exact B2 size of all 4-input functions via NPN classes (size is NPN-invariant in B2:
input/output negations are absorbed into adjacent gate tables; size-0 functions are closed under NPN)."""
import itertools, sys, time, json
from collections import Counter
from circuit_sat import min_size
n=4; R=16
perms=list(itertools.permutations(range(n)))
def transform(f,p,neg,on):
    g=0
    for r in range(R):
        bits=[(r>>i)&1 for i in range(n)]
        src=0
        for i in range(n):
            src|=(bits[p[i]]^((neg>>i)&1))<<i
        v=((f>>src)&1)^on
        g|=v<<r
    return g
rep={}
for f in range(1<<R):
    if f in rep: continue
    orb={transform(f,p,neg,on) for p in perms for neg in range(16) for on in (0,1)}
    for g in orb: rep[g]=f
classes=sorted(set(rep.values()))
print("classes",len(classes),file=sys.stderr)
size={}; t0=time.time()
for f in classes:
    tt=tuple((f>>r)&1 for r in range(R))
    s,_=min_size(4,tt)
    size[f]=s; print(f,s,"%.1f"%(time.time()-t0),flush=True)
dist=Counter(size[rep[f]] for f in range(1<<R))
print("class dist",sorted(Counter(size.values()).items()))
print("function dist",sorted(dist.items()), "time %.0fs"%(time.time()-t0))
json.dump({str(k):v for k,v in size.items()},open("results/b2_size_4input_npn.json","w"))
