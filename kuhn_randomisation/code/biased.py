"""P1 with one coin of KNOWN bias p (P(heads)=p) flipped at any decision he chooses:
each decision's probability is 0, p, 1-p or 1. V_n(p) = best guarantee."""
import os, sys, time, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kuhn import *
from perfect import Vstar

def coin_beh(p):
    vals = sorted(set([Fr(0), p, 1 - p, Fr(1)]))
    out = []
    for s in vals:
        if s == 1: out.append((s, Fr(0))); continue
        for t in vals: out.append((s, t))
    return out

def V_coin(n, p, time_limit=300):
    beh = coin_beh(p)
    D = p.denominator
    plans = [tuple(int(v * D * D) for v in plan_from_behaviour(*b)) for b in beh]
    res = p1_solve(n, [plans] * n, integer=True, abs_gap=0.5, time_limit=time_limit)
    strat = {c + 1: beh[res['choice'][c]] for c in range(n)}
    plan = {c: plan_from_behaviour(*strat[c]) for c in strat}
    val = Fr(p1_guarantee_sum(n, plan), n * (n - 1))
    return val, strat, res['status']

if __name__ == '__main__':
    n0, n1, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    out = {}
    for n in range(n0, n1 + 1):
        t0 = time.time()
        vs = Vstar(n)
        curve = []
        for j in range(0, N // 2 + 1):
            p = Fr(j, N)
            v, s, st = V_coin(n, p)
            assert st == 'Optimal', (n, p, st)
            curve.append((str(p), str(v)))
        vals = [Fr(v) for _, v in curve]
        best = max(vals)
        bestp = [p for p, v in curve if Fr(v) == best]
        perfect = [p for p, v in curve if Fr(v) == vs]
        v_half = Fr(curve[-1][1])
        out[n] = dict(curve=curve, Vstar=str(vs))
        print(f"n={n:2d} V*={float(vs):+.5f} V(1/2)={float(v_half):+.5f} best={float(best):+.5f} at p={bestp[:6]} perfect at {perfect[:6]} ({time.time()-t0:.0f}s)", flush=True)
    json.dump(out, open(f'biased_{n0}_{n1}_{N}.json', 'w'))
