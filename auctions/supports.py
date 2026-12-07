#!/usr/bin/env python3
"""An independent search for the symmetric equilibria in behavioural strategies of the all-pay auction
with two bidders, by enumeration of supports and linear programming.
Python 3 with NumPy and SciPy:      python3 supports.py      (writes supports.json)
Values i.i.d. uniform on {0,...,x}, bids in {0,...,x}, S = x + 1; ties lost by both bidders ('lost') or
broken at random ('fair').  The search uses nothing proved in Part III (no monotonicity, no recursion):
only that a bid above the value is never a best reply.  A support profile assigns to every value v a
nonempty set A(v) of bids in {0,...,v}.  For a given profile, the strategies sigma with sigma(v)
concentrated on A(v), every bid of A(v) a best reply of v and no other bid better, form a polytope,
since the payoffs U(v, b) = v W(b) - 2 S b are linear in sigma; every symmetric equilibrium lies in the
polytope of its own support profile.  Each polytope is tested for emptiness by linear programming
(HiGHS, floating point); a nonempty one is a single point if a random linear function has the same
maximum and minimum on it.  The environment variables XLOST (default 5) and XFAIR (default 4) set the
largest x for the two rules."""
import json
import os
import time
from itertools import combinations, product

import numpy as np
from scipy.optimize import linprog

TOL = 1e-7


def numbers(x):
    """H(0), ..., H(T) of Theorem 16, in floating point"""
    S = x + 1
    H, a = [], 0.0
    while a < S:
        v = max(1, int(a))
        while v * (v + 1 - a) <= S:
            v += 1
        a = min(float(S), max(float(v), a + S / v))
        H.append(a)
    return H + [float(S)] * (S - len(H))


def search(x, rule, rng):
    S = x + 1
    sets = [[list(c) for r in range(1, v + 2) for c in combinations(range(v + 1), r)] for v in range(S)]
    profiles, found = 0, []
    for profile in product(*sets):
        profiles += 1
        index = {}
        for v in range(S):
            for b in profile[v]:
                index[(v, b)] = len(index)
        n = len(index)
        W = np.zeros((S, n))                       # W[b] . sigma = W(b)
        for (u, j), i in index.items():
            W[j + 1:, i] += 2
            if rule == 'fair':
                W[j, i] += 1
        Aeq, beq, Aub, bub = [], [], [], []
        for v in range(S):
            row = np.zeros(n)
            row[[index[(v, b)] for b in profile[v]]] = 1
            Aeq.append(row)
            beq.append(1.0)
            ref = profile[v][0]
            for b in range(S):                     # U(v, b) - U(v, ref) = 0 on A(v), <= 0 elsewhere
                if b != ref:
                    row = v * (W[b] - W[ref])
                    if b in profile[v]:
                        Aeq.append(row)
                        beq.append(2.0 * S * (b - ref))
                    else:
                        Aub.append(row)
                        bub.append(2.0 * S * (b - ref))
        kw = dict(A_ub=np.array(Aub) if Aub else None, b_ub=np.array(bub) if bub else None,
                  A_eq=np.array(Aeq), b_eq=np.array(beq), bounds=[(0, 1)] * n, method='highs')
        if linprog(np.zeros(n), **kw).status != 0:
            continue
        w = rng.standard_normal(n)
        lo, hi = linprog(w, **kw), linprog(-w, **kw)
        assert lo.status == 0 and hi.status == 0
        c = np.zeros(S)
        for (u, j), i in index.items():
            c[j] += lo.x[i]
        found.append({'profile': [list(a) for a in profile], 'H': np.cumsum(c).tolist(),
                      'point': bool(abs(lo.fun + hi.fun) < TOL)})
    return profiles, found


def main():
    t0 = time.time()
    rng = np.random.default_rng(2026)
    XL, XF = int(os.environ.get('XLOST', 5)), int(os.environ.get('XFAIR', 4))
    out = {'lost': [], 'fair': [], 'xlost': XL, 'xfair': XF}
    for x in range(0, XL + 1):
        profiles, found = search(x, 'lost', rng)
        H = numbers(x)
        assert found and all(f['point'] for f in found), x
        assert all(max(abs(a - b) for a, b in zip(f['H'], H)) < TOL for f in found), x
        out['lost'].append({'x': x, 'profiles': profiles, 'nonempty': len(found)})
        print(f'ties lost, x = {x}: {profiles} support profiles, {len(found)} nonempty polytopes, each a '
              f'single point, the equilibrium of Theorem 16', flush=True)
    for x in range(0, XF + 1):
        profiles, found = search(x, 'fair', rng)
        assert found, x
        ends = sorted({tuple(round(h, 6) for h in f['H']) for f in found})
        out['fair'].append({'x': x, 'profiles': profiles, 'nonempty': len(found),
                            'points': all(f['point'] for f in found), 'H': [list(e) for e in ends]})
        print(f'ties fair, x = {x}: {profiles} support profiles, {len(found)} nonempty polytopes, '
              f'{"each a single point" if out["fair"][-1]["points"] else "not all single points"}; '
              f'numbers H found: {ends}', flush=True)
    out['seconds'] = round(time.time() - t0)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'supports.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print(f'Done in {out["seconds"]} seconds.')


if __name__ == '__main__':
    main()
