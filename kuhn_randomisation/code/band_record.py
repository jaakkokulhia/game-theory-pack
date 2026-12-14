"""Record: largest symmetric bias band with an optimal one-coin strategy, n = 25 (n = 7 mod 18).
R(e) at e = 1/4 (expected V*) and at e = 1/4 + 1/1000 (expected < V*)."""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from robust import *
out = {}
for n in [int(x) for x in sys.argv[1].split(',')]:
    vs = Vstar(n); rows = []
    for e in (Fr(1, 4), Fr(1, 4) + Fr(1, 1000)):
        t0 = time.time()
        sel, res = robust_milp(n, e, npts=9, time_limit=3000)
        wc, _ = worst_case(n, sel, e, samples=200)
        rows.append(dict(e=str(e), worst=str(wc), perfect=(wc == vs), status=res['status'],
                         milp_bound=res.get('bound'), milp_obj=res['obj'], seconds=round(time.time() - t0)))
        print(n, rows[-1], flush=True)
    out[n] = dict(Vstar=str(vs), rows=rows)
json.dump(out, open('band_record.json', 'w'), indent=1)
