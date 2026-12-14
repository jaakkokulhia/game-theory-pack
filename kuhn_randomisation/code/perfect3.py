"""Exact test: can P1 attain V* with k equally likely outcomes per decision?
Opt(P1) = { x : x uses only best replies to y*, and y* is a best reply to x },
for any optimal y* of P2 (here the paper's, verified optimal exactly for each n).
'y* best reply to x' = sign conditions on z(d) = B+(d) - 3B-(d) and
w(d) = CC+(d) - CC-(d) - 2CF+(d) at every card d of P2.
Feasibility over the k-grid is an integer programme; any solution is re-checked
exactly (guarantee == V* in rational arithmetic)."""
import os, sys, time, math, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kuhn import *
from perfect import y_paper, p1_action_values, Vstar

def best_sets(n, y):
    vals = p1_action_values(n, *y)
    return {c: {a for a, v in vals[c].items() if v == max(vals[c].values())} for c in vals}

def grid_opts_for_support(k, A):
    L = []
    for i in range(k + 1):
        s = Fr(i, k)
        if s > 0 and 'B' not in A: continue
        if i == k: L.append((s, Fr(0))); continue
        for j in range(k + 1):
            t = Fr(j, k)
            if t > 0 and 'CC' not in A: continue
            if t < 1 and 'CF' not in A: continue
            L.append((s, t))
    return L

def perfect_k(n, k, y=None, best=None, time_limit=600):
    y = y or y_paper(n)
    gam, bet = y
    target = Vstar(n) * n * (n - 1)
    assert Fr(p2_guarantee_sum(n, gam, bet)) == target
    best = best or best_sets(n, y)
    opts = {c: grid_opts_for_support(k, best[c]) for c in range(1, n + 1)}
    # one-hot over each card's options; plans scaled by k^2 -> integers
    plans = {c: [tuple(int(v * k * k) for v in plan_from_behaviour(*b)) for b in opts[c]] for c in opts}
    nz = [len(opts[c]) for c in range(1, n + 1)]
    off = np.concatenate([[0], np.cumsum(nz)]); Z = int(off[-1])
    rows, cols, vals, rlo, rhi = [], [], [], [], []
    r = 0
    BIG = 1e9
    def add_row(coefs, lo, hi):
        nonlocal r
        for j, a in coefs.items():
            if a != 0:
                rows.append(r); cols.append(j); vals.append(float(a))
        rlo.append(lo); rhi.append(hi); r += 1
    for d in range(1, n + 1):
        zc, wc = {}, {}
        for c in range(1, n + 1):
            if c == d: continue
            for o, (B, CC, CF) in enumerate(plans[c]):
                j = int(off[c - 1] + o)
                if c > d:
                    zc[j] = zc.get(j, 0) + B
                    wc[j] = wc.get(j, 0) + CC - 2 * CF
                else:
                    zc[j] = zc.get(j, 0) - 3 * B
                    wc[j] = wc.get(j, 0) - CC
        g, b = gam[d], bet[d]
        # P2 calls iff z<=0 is fine; folding needs z>=0; mixing needs z==0
        if g == 1: add_row(zc, -BIG, 0)
        elif g == 0: add_row(zc, 0, BIG)
        else: add_row(zc, 0, 0)
        if b == 1: add_row(wc, -BIG, 0)
        elif b == 0: add_row(wc, 0, BIG)
        else: add_row(wc, 0, 0)
    for c in range(1, n + 1):
        add_row({int(off[c - 1] + o): 1 for o in range(nz[c - 1])}, 1, 1)
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, Z))
    res = solve_highs(np.zeros(Z), A, rlo, rhi, np.zeros(Z), np.ones(Z), [1] * Z,
                      maximize=True, time_limit=time_limit)
    if res['status'] == 'Optimal':
        beh = {c: opts[c][int(np.argmax(res['x'][off[c - 1]:off[c]]))] for c in range(1, n + 1)}
        plan = {c: plan_from_behaviour(*beh[c]) for c in beh}
        if p1_guarantee_sum(n, plan) == target:
            return True, beh
        raise RuntimeError(f"inexact solution n={n} k={k}")
    if res['status'] == 'Infeasible':
        return False, None
    return None, res['status']

if __name__ == '__main__':
    n0, n1 = int(sys.argv[1]), int(sys.argv[2])
    ks = [int(x) for x in sys.argv[3].split(',')]
    out = {}
    for n in range(n0, n1 + 1):
        t0 = time.time()
        y = y_paper(n); best = best_sets(n, y)
        res = {}
        for k in ks:
            ok, _ = perfect_k(n, k, y, best)
            res[k] = ok
        good = [k for k in ks if res[k]]
        unk = [k for k in ks if res[k] is None]
        out[n] = dict(good=good, unknown=unk)
        nfree = sum(1 for c in best if len(best[c]) > 1)
        print(f"n={n:3d} r={n%18:2d} indiff={nfree:2d} perfect: {good}{'  UNKNOWN '+str(unk) if unk else ''} ({time.time()-t0:.1f}s)", flush=True)
    json.dump(out, open(f'perfect3_{n0}_{n1}.json', 'w'))
