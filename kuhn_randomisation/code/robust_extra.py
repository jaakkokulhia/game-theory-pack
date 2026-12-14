"""For the unknown-bias section:
 (1) R(e) and, among strategies attaining R(e), the best guarantee at a fair coin (cost of robustness);
 (2) exact break-even bias of the naive strategy (fair-coin optimum with fewest flips, worst orientation)."""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from robust import *
from robust_curves import fewest_flip_fair_optimal, orientations
import scipy.sparse as sp

def robust_then_fair(n, e, npts=9):
    sel, res = robust_milp(n, e, npts=npts)
    R, _ = worst_case(n, sel, e, samples=200)
    if e == 0: return R, G_exact(n, sel, Fr(1, 2)), sel
    # stage 2: re-solve with t >= R*n(n-1) and objective = sum at p = 1/2 (grid index npts//2)
    kinds = coin_kinds(); nk = len(kinds); Z = n * nk
    ps = [Fr(1, 2) - e + 2 * e * i / (npts - 1) for i in range(npts)]
    assert ps[npts // 2] == Fr(1, 2)
    # rebuild the model by calling robust_milp's internals: simplest is to copy its construction
    import robust as RB
    P = len(ps); ncol = Z + 2 * n * P + 1; tcol = ncol - 1
    rows, cols, vals, rlo, rhi = [], [], [], [], []; r = 0; BIG = 1e9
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
                    coef[0][j] = coef[0].get(j, 0) + B; coef[1][j] = coef[1].get(j, 0) + 2 * g * B
                    coef[2][j] = coef[2].get(j, 0) + g * (CC + CF); coef[3][j] = coef[3].get(j, 0) + 2 * g * CC - CF
            for q in range(4):
                var = ui if q < 2 else vi
                rows.append(r); cols.append(var); vals.append(1.0)
                for j, a in coef[q].items():
                    if a != 0: rows.append(r); cols.append(j); vals.append(-a)
                rlo.append(-BIG); rhi.append(0.0); r += 1
        rows.append(r); cols.append(tcol); vals.append(1.0)
        for d in range(1, n + 1):
            ui = Z + (ip * n + d - 1) * 2
            rows.append(r); cols.append(ui); vals.append(-1.0); rows.append(r); cols.append(ui + 1); vals.append(-1.0)
        rlo.append(-BIG); rhi.append(0.0); r += 1
    for c in range(n):
        for o in range(nk): rows.append(r); cols.append(c * nk + o); vals.append(1.0)
        rlo.append(1); rhi.append(1); r += 1
    rows.append(r); cols.append(tcol); vals.append(1.0); rlo.append(float(R * n * (n - 1)) - 1e-7); rhi.append(BIG); r += 1
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, ncol))
    cost = np.zeros(ncol)
    ih = npts // 2
    for d in range(1, n + 1):
        ui = Z + (ih * n + d - 1) * 2; cost[ui] = 1.0; cost[ui + 1] = 1.0
    clo = np.concatenate([np.zeros(Z), -BIG * np.ones(ncol - Z)]); chi = np.concatenate([np.ones(Z), BIG * np.ones(ncol - Z)])
    res2 = solve_highs(cost, A, rlo, rhi, clo, chi, [1] * Z + [0] * (ncol - Z), maximize=True,
                       rel_gap=1e-9, abs_gap=1e-9, time_limit=600)
    sel2 = {c + 1: kinds[int(np.argmax(res2['x'][c * nk:(c + 1) * nk]))] for c in range(n)}
    R2, _ = worst_case(n, sel2, e, samples=200)
    if R2 < R:   # keep the first solution if the second does not reach R exactly
        return R, G_exact(n, sel, Fr(1, 2)), sel
    return R2, G_exact(n, sel2, Fr(1, 2)), sel2

def naive_break_even(n, V1):
    sel0, v2 = fewest_flip_fair_optimal(n)
    oris = list(orientations(sel0))
    f = lambda e: min(worst_case(n, o, e, samples=200)[0] for o in oris)
    if f(Fr(1, 2)) >= V1: return None, sel0
    lo, hi = Fr(0), Fr(1, 2)
    for _ in range(30):
        mid = (lo + hi) / 2
        if f(mid) > V1: lo = mid
        else: hi = mid
    return (lo, hi), sel0

if __name__ == '__main__':
    from kuhn import p1_V_k
    ns = [int(x) for x in sys.argv[1].split(',')]
    eps = [Fr(i, 40) for i in range(0, 21)]
    out = {}
    for n in ns:
        t0 = time.time()
        V1 = p1_V_k(n, 1)[0]
        be, sel0 = naive_break_even(n, V1)
        rows = []
        for e in eps:
            R, fair, sel = robust_then_fair(n, e)
            rows.append([str(e), str(R), str(fair), describe(sel)])
        out[n] = dict(V1=str(V1), naive_break_even=None if be is None else [str(be[0]), str(be[1])],
                      naive_strategy=describe(sel0), rows=rows)
        print(f"n={n}: naive break-even {None if be is None else float(be[0])}; "
              + " ".join(f"{float(Fr(e)):.3f}:{float(Fr(R)):+.5f}/{float(Fr(f)):+.5f}" for e, R, f, _ in rows[::4])
              + f" ({time.time()-t0:.0f}s)", flush=True)
    json.dump(out, open('robust_extra.json', 'w'), indent=1)
