import json, sys
from circuit_sat import min_size
bf=json.load(open(sys.argv[1]))
mism=0; dist={}
for f in range(256):
    tt=tuple((f>>r)&1 for r in range(8))
    s=min_size(3,tt)
    s = s[0] if isinstance(s,tuple) else s
    dist[s]=dist.get(s,0)+1
    if s!=bf[str(f)]: mism+=1; print("MISMATCH",f,s,bf[str(f)])
print("mismatches",mism,sorted(dist.items()))
