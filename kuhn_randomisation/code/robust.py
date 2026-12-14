"""Robust design against an UNKNOWN bias: the opener's coin lands heads with some
p in [1/2-e, 1/2+e], known to the responder (worst case). Each decision is pure, or a
flip with heads->first action (H) or tails->first action (T).
R(e) = max_x min_{|p-1/2|<=e} G(x, p)."""
import os, sys, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kuhn import *
from perfect import Vstar

KINDS = ['0', '1', 'H', 'T']
def prob(kind, p):
    return {'0': 0, '1': 1, 'H': p, 'T': 1 - p}[kind]

def coin_kinds():
    out = []
    for s in KINDS:
        if s == '1': out.append(('1', '0')); continue
        for t in KINDS: out.append((s, t))
    return out

def plan_at(kind, p):
    s, t = prob(kind[0], p), prob(kind[1], p)
    return plan_from_behaviour(s, t)

def G_exact(n, kinds, p):
    plan = {c: plan_at(kinds[c], p) for c in kinds}
    return Fr(p1_guarantee_sum(n, plan), n * (n - 1))

def worst_case(n, kinds, e, samples=400):
    """min over p in [1/2-e, 1/2+e] of G, by exact evaluation on a fine rational grid
    (G is piecewise polynomial of degree <= 2 with concave kinks; minima at ends or vertices)."""
    lo, hi = Fr(1, 2) - e, Fr(1, 2) + e
    best = None
    for i in range(samples + 1):
        p = lo + (hi - lo) * i / samples
        g = G_exact(n, kinds, p)
        if best is None or g < best[0]: best = (g, p)
    return best

def robust_milp(n, e, npts=9, time_limit=600):
    kinds = coin_kinds()
    ps = [Fr(1, 2) - e + 2 * e * i / (npts - 1) for i in range(npts)] if e > 0 else [Fr(1, 2)]
    nk = len(kinds); Z = n * nk
    # columns: z (Z), u_{d,i}, v_{d,i} (2 n npts), t (1)
    P = len(ps)
    ncol = Z + 2 * n * P + 1
    rows, cols, vals, rlo, rhi = [], [], [], [], []
    r = 0; BIG = 1e9
    tcol = ncol - 1
    for ip, p in enumerate(ps):
        plans = [tuple(float(x) for x in plan_at(kd, p)) for kd in kinds]
        for d in range(1, n + 1):
            ui = Z + (ip * n + d - 1) * 2; vi = ui + 1
            coef = [dict(), dict(), dict(), dict()]
            for c in range(1, n + 1):
                if c == d: continue
                g = sgn(c - d)
                for o, (B, CC, CF) in enumerate(plans):
                    j = (c - 1) * nk + o
                    coef[0][j] = coef[0].get(j, 0) + B
                    coef[1][j] = coef[1].get(j, 0) + 2 * g * B
                    coef[2][j] = coef[2].get(j, 0) + g * (CC + CF)
                    coef[3][j] = coef[3].get(j, 0) + 2 * g * CC - CF
            for q in range(4):
                var = ui if q < 2 else vi
                rows.append(r); cols.append(var); vals.append(1.0)
                for j, a in coef[q].items():
                    if a != 0: rows.append(r); cols.append(j); vals.append(-a)
                rlo.append(-BIG); rhi.append(0.0); r += 1
        # t <= sum_d (u+v) at this p
        rows.append(r); cols.append(tcol); vals.append(1.0)
        for d in range(1, n + 1):
            ui = Z + (ip * n + d - 1) * 2
            rows.append(r); cols.append(ui); vals.append(-1.0)
            rows.append(r); cols.append(ui + 1); vals.append(-1.0)
        rlo.append(-BIG); rhi.append(0.0); r += 1
    for c in range(n):
        for o in range(nk):
            rows.append(r); cols.append(c * nk + o); vals.append(1.0)
        rlo.append(1); rhi.append(1); r += 1
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, ncol))
    cost = np.zeros(ncol); cost[tcol] = 1.0
    clo = np.concatenate([np.zeros(Z), -BIG * np.ones(ncol - Z)])
    chi = np.concatenate([np.ones(Z), BIG * np.ones(ncol - Z)])
    integ = [1] * Z + [0] * (ncol - Z)
    res = solve_highs(cost, A, rlo, rhi, clo, chi, integ, maximize=True, rel_gap=1e-9,
                      abs_gap=1e-9, time_limit=time_limit)
    x = res['x']
    sel = {c + 1: kinds[int(np.argmax(x[c * nk:(c + 1) * nk]))] for c in range(n)}
    return sel, res

def describe(kinds):
    out = []
    for c, (s, t) in kinds.items():
        if s == '1': out.append(f"{c}:bet")
        elif s == '0': out.append(f"{c}:chk/" + {'0': 'fold', '1': 'call', 'H': 'call@H', 'T': 'call@T'}[t])
        else: out.append(f"{c}:bet@{s}/" + {'0': 'fold', '1': 'call', 'H': 'call@H', 'T': 'call@T'}[t])
    return " ".join(out)

if __name__ == '__main__':
    n0, n1 = int(sys.argv[1]), int(sys.argv[2])
    eps = [Fr(x) for x in sys.argv[3].split(',')]
    out = {}
    for n in range(n0, n1 + 1):
        vs = Vstar(n)
        out[n] = {}
        for e in eps:
            t0 = time.time()
            sel, res = robust_milp(n, e)
            wc, pw = worst_case(n, sel, e)
            nflips = sum((s in 'HT') + (t in 'HT' and s != '1') for s, t in sel.values())
            out[n][str(e)] = dict(worst=str(wc), at=str(pw), milp=res['obj'] / (n * (n - 1)),
                                  fair=str(G_exact(n, sel, Fr(1, 2))), strat=describe(sel))
            print(f"n={n:2d} e={float(e):.3f} R={float(wc):+.5f} (milp {res['obj']/(n*(n-1)):+.5f}) "
                  f"at fair {float(G_exact(n, sel, Fr(1,2))):+.5f}  V*={float(vs):+.5f} flips={nflips} "
                  f"[{describe(sel)}] ({time.time()-t0:.1f}s)", flush=True)
    json.dump(out, open(f'robust_{n0}_{n1}.json', 'w'))
