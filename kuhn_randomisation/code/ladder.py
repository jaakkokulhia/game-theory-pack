import os, sys, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kuhn import *

def kappa(n):
    return [Fr(1,2), Fr(1,9), Fr(1,2), Fr(1,3), Fr(11,18), Fr(1,3)][n % 6]
def Vstar(n):
    return (kappa(n) - Fr(n*(n+1), 18)) / (n*(n-1))

nmax = int(sys.argv[1]); kmax = int(sys.argv[2])
out = {}
for n in range(3, nmax+1):
    vs = Vstar(n)
    row = []
    t0 = time.time()
    for k in range(1, kmax+1):
        v, s, r = p1_V_k(n, k, time_limit=600)
        assert p1_guarantee_tree(n, s) == v
        ok = r['status']
        row.append((k, v, ok))
    out[n] = row
    # gaps in units of 1/(n(n-1)) chips
    gaps = [ (vs - v) * n*(n-1) for k, v, _ in row]
    print(f"n={n:2d} ({time.time()-t0:5.1f}s) V*={float(vs):+.5f} gap*n(n-1): " +
          " ".join(f"{str(g):>6s}" for g in gaps), flush=True)
    stats = set(ok for _,_,ok in row)
    if stats != {'Optimal'}: print('   statuses', stats)
json.dump({n: [(k, str(v), ok) for k, v, ok in row] for n, row in out.items()}, open(f'ladder_p1_{nmax}_{kmax}.json','w'))
