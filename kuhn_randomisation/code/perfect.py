"""For which k does a k-outcome device let P1 attain V* exactly?
Any optimal P1 strategy is a best reply to any optimal P2 strategy y*, so P1's
support per card is restricted to his best actions against y*."""
import os, sys, time, itertools, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kuhn import *

def kappa(n):
    return [Fr(1,2), Fr(1,9), Fr(1,2), Fr(1,3), Fr(11,18), Fr(1,3)][n % 6]
def Vstar(n):
    return (kappa(n) - Fr(n*(n+1), 18)) / (n*(n-1))

def y_paper(n):
    """P2 strategy described in the paper (Section 6 / App. B)."""
    gam = {d: Fr(0) for d in range(1, n+1)}; bet = {d: Fr(0) for d in range(1, n+1)}
    C = Fr(2*(n-1), 3); fC = math.floor(C)
    for d in range(n - fC + 1, n+1): gam[d] = Fr(1)
    if C - fC > 0: gam[n - fC] = C - fC
    L = Fr(n-1, 6); fL = math.floor(L)
    for d in range(1, fL+1): bet[d] = Fr(1)
    if L - fL > 0: bet[fL+1] += L - fL
    H = Fr(n-1, 2); fH = math.floor(H)
    for d in range(n - fH + 1, n+1): bet[d] = Fr(1)
    if H - fH > 0: bet[n - fH] += H - fH
    return gam, bet

def p1_action_values(n, gam, bet):
    vals = {}
    for c in range(1, n+1):
        Gm = sum(gam[d] for d in range(1, c)); Gp = sum(gam[d] for d in range(c+1, n+1))
        bm = sum(bet[d] for d in range(1, c)); bp = sum(bet[d] for d in range(c+1, n+1))
        vals[c] = {'B': (n-1) + Gm - 3*Gp, 'CC': (2*c-n-1) + bm - bp, 'CF': (2*c-n-1) - 2*bm}
    return vals

def restricted_options(n, k, best):
    """best: dict c -> set of best actions. Returns per-card list of behaviours (s,t) on the k-grid
    whose plan puts weight only on best actions."""
    grid = [Fr(i, k) for i in range(k+1)]
    opts = {}
    for c in range(1, n+1):
        A = best[c]; L = []
        for s in grid:
            if s > 0 and 'B' not in A: continue
            if s == 1: L.append((s, Fr(0))); continue
            for t in grid:
                if t > 0 and 'CC' not in A: continue
                if t < 1 and 'CF' not in A: continue
                L.append((s, t))
        opts[c] = L
    return opts

def perfect_k(n, k, y=None, enum_limit=2_000_000):
    vs = Vstar(n)
    gam, bet = y if y is not None else y_paper(n)
    assert Fr(p2_guarantee_sum(n, gam, bet), n*(n-1)) == vs, "y* not optimal"
    vals = p1_action_values(n, gam, bet)
    best = {c: {a for a, v in vals[c].items() if v == max(vals[c].values())} for c in vals}
    opts = restricted_options(n, k, best)
    free = [c for c in opts if len(opts[c]) > 1]
    fixed = {c: opts[c][0] for c in opts if len(opts[c]) == 1}
    size = math.prod(len(opts[c]) for c in free)
    target = vs * n * (n-1)
    if size <= enum_limit:
        for combo in itertools.product(*[opts[c] for c in free]):
            beh = dict(fixed); beh.update(zip(free, combo))
            plan = {c: plan_from_behaviour(*beh[c]) for c in beh}
            if p1_guarantee_sum(n, plan) == target:
                return True, beh, free, size
        return False, None, free, size
    # MILP feasibility on restricted options (plans scaled by k^2)
    options = []
    for c in range(1, n+1):
        options.append([tuple(int(x * k * k) for x in plan_from_behaviour(*b)) for b in opts[c]])
    res = p1_solve(n, options, integer=True, min_obj=float(target * k * k) - 1e-6, abs_gap=0.5)
    if res['status'] in ('Optimal',):
        beh = {c+1: opts[c+1][res['choice'][c]] for c in range(n)}
        plan = {c: plan_from_behaviour(*beh[c]) for c in beh}
        ok = p1_guarantee_sum(n, plan) == target
        return ok, beh, free, size
    return False, None, free, size

if __name__ == '__main__':
    n0, n1, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for n in range(n0, n1+1):
        t0 = time.time()
        ks = []
        frees = None
        for k in range(1, kmax+1):
            ok, beh, free, size = perfect_k(n, k)
            frees = free
            if ok: ks.append(k)
        print(f"n={n:3d} r={n%18:2d} free cards={frees} perfect k<= {kmax}: {ks}  ({time.time()-t0:.1f}s)", flush=True)
