import os, sys, time, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from robust import *

def fewest_flip_fair_optimal(n):
    """Best guarantee at a fair coin (V2), then fewest flips among such strategies."""
    kinds = coin_kinds(); nk = len(kinds)
    plans = [tuple(int(x * 4) for x in plan_at(kd, Fr(1, 2))) for kd in kinds]
    A, rlo, rhi, cost, clo, chi, off, Z = p1_model(n, [plans] * n)
    # stage 1: V2
    r1 = solve_highs(cost, A, rlo, rhi, clo, chi, [1] * Z + [0] * (2 * n), maximize=True, abs_gap=0.5)
    v2s = round(r1['obj'])
    # stage 2: min flips s.t. sum(u+v) >= v2s
    A2 = sp.vstack([A, sp.csr_matrix(cost.reshape(1, -1))]).tocsc()
    rlo2 = list(rlo) + [v2s - 1e-6]; rhi2 = list(rhi) + [1e9]
    fc = np.zeros(len(cost))
    for c in range(n):
        for o, (s, t) in enumerate(kinds):
            fc[off[c] + o] = (s in 'HT') + (t in 'HT' and s != '1')
    r2 = solve_highs(fc, A2, rlo2, rhi2, clo, chi, [1] * Z + [0] * (2 * n), maximize=False, abs_gap=0.5)
    sel = {c + 1: kinds[int(np.argmax(r2['x'][off[c]:off[c + 1]]))] for c in range(n)}
    return sel, Fr(v2s, 4 * n * (n - 1))

def orientations(sel):
    flips = [(c, i) for c, kd in sel.items() for i in range(2) if kd[i] in 'HT' and not (i == 1 and kd[0] == '1')]
    for bits in itertools.product((0, 1), repeat=len(flips)):
        new = {c: list(kd) for c, kd in sel.items()}
        for (c, i), b in zip(flips, bits):
            if b: new[c][i] = 'T' if new[c][i] == 'H' else 'H'
        yield {c: tuple(v) for c, v in new.items()}

if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]
    eps = [Fr(i, 40) for i in range(0, 21)]
    out = {}
    for n in ns:
        t0 = time.time()
        vs = Vstar(n)
        sel0, v2 = fewest_flip_fair_optimal(n)
        assert G_exact(n, sel0, Fr(1, 2)) == v2
        oris = list(orientations(sel0))
        naive = []
        for e in eps:
            naive.append(min(worst_case(n, o, e, samples=120)[0] for o in oris))
        rob, fair_cost, strats = [], [], []
        for e in eps:
            sel, res = robust_milp(n, e, npts=9)
            wc, _ = worst_case(n, sel, e, samples=200)
            rob.append(wc); fair_cost.append(G_exact(n, sel, Fr(1, 2))); strats.append(describe(sel))
        out[n] = dict(eps=[str(e) for e in eps], naive=[str(v) for v in naive], robust=[str(v) for v in rob],
                      robust_at_fair=[str(v) for v in fair_cost], strats=strats, V2=str(v2), Vstar=str(vs),
                      naive_strategy=describe(sel0))
        print(f"n={n} V*={float(vs):+.5f} V2={float(v2):+.5f} naive strat [{describe(sel0)}] ({time.time()-t0:.0f}s)")
        for e, a, b, f in zip(eps, naive, rob, fair_cost):
            print(f"   e={float(e):.3f} naive={float(a):+.5f} robust={float(b):+.5f} robust@fair={float(f):+.5f}")
        sys.stdout.flush()
    json.dump(out, open('robust_curves_' + '_'.join(map(str, ns)) + '.json', 'w'))
