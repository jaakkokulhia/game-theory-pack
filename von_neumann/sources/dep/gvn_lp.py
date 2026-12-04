#!/usr/bin/env python3
"""Linear programmes (floating point, NumPy and SciPy with HiGHS) for the game with one or several bet sizes on an
arbitrary finite deal, and comparisons with the exact formulas of gvn_laws.py, gvn_decks.py and gvn_bets.py
of the companion paper on hand distributions, suits and bets.     python3 gvn_lp.py      writes data/lp.json"""
import json, random, time
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog


def lp_basic(w, sg, b):
    """w[i][j]: weight of the deal (i, j); sg[i][j]: sign of the showdown.  Returns the value
    (sum of weight times payoff), an optimal calling vector and an optimal betting vector."""
    w, sg = np.asarray(w, float), np.asarray(sg, float)
    I, J = w.shape
    a = (w * (1 - sg)).sum(axis=1)                 # gain of a bet that is never called
    M = w * ((b + 1) * sg - 1)                     # change when the bet is called
    res = linprog(np.concatenate([np.ones(I), np.zeros(J)]), A_ub=np.hstack([-np.eye(I), M]), b_ub=-a,
                  bounds=[(0, None)] * I + [(0, 1)] * J, method='highs')
    res2 = linprog(-np.concatenate([a, np.ones(J)]), A_ub=np.hstack([-M.T, np.eye(J)]), b_ub=np.zeros(J),
                   bounds=[(0, 1)] * I + [(None, 0)] * J, method='highs')
    assert res.status == 0 and res2.status == 0 and abs(res.fun + res2.fun) < 1e-7
    return (w * sg).sum() + res.fun, res.x[I:], res2.x[:I]


def lp_multi(w, sg, bets):
    """Several bet sizes: the first player checks or chooses a bet, the second folds or calls."""
    w, sg = np.asarray(w, float), np.asarray(sg, float)
    I, J = w.shape
    k = len(bets)
    a = (w * (1 - sg)).sum(axis=1)
    rows = []
    for t, b in enumerate(bets):
        A = np.zeros((I, I + k * J))
        A[:, :I] = -np.eye(I)
        A[:, I + t * J: I + (t + 1) * J] = w * ((b + 1) * sg - 1)
        rows.append(A)
    res = linprog(np.concatenate([np.ones(I), np.zeros(k * J)]), A_ub=np.vstack(rows),
                  b_ub=np.concatenate([-a] * k), bounds=[(0, None)] * I + [(0, 1)] * (k * J), method='highs')
    assert res.status == 0
    return (w * sg).sum() + res.fun


def signs(K):
    return [[(i > j) - (i < j) for j in range(K)] for i in range(K)]


if __name__ == '__main__':
    import gvn_laws, gvn_decks, gvn_bets
    t0 = time.time()
    rng = random.Random(7)
    out = {}
    # Theorem 2 of the companion paper on hand distributions, suits and bets: independent discrete laws with ties
    n1 = 0
    for _ in range(500):
        K = rng.randint(2, 8)
        f, g = gvn_laws.random_law(K, rng), gvn_laws.random_law(K, rng)
        b = Fr(rng.choice([1, 2, 3, 5, 7]), rng.choice([1, 2, 3]))
        val = gvn_laws.solve(f, g, b)[0]
        v = lp_basic([[float(f[i] * g[j]) for j in range(K)] for i in range(K)], signs(K), float(b))[0]
        assert abs(float(val) - v) < 1e-9
        n1 += 1
    out['laws'] = n1
    # Theorem 4 of the companion paper on hand distributions, suits and bets: card by card, both ways of dealing
    n2 = 0
    for _ in range(300):
        ms = [rng.randint(1, 4) for _ in range(rng.randint(1, 6))]
        if sum(ms) < 2: continue
        rho = rng.randint(0, 1)
        b = Fr(rng.choice([1, 2, 3, 5, 7]), rng.choice([1, 2, 3]))
        val = gvn_decks.solve(ms, b, rho)[0]
        ranks = [i for i, m in enumerate(ms) for _ in range(m)]
        N = len(ranks)
        w = [[0.0 if (rho and x == y) else 1.0 for y in range(N)] for x in range(N)]
        sg = [[(ranks[x] > ranks[y]) - (ranks[x] < ranks[y]) for y in range(N)] for x in range(N)]
        assert abs(float(val) - lp_basic(w, sg, float(b))[0]) < 1e-7
        n2 += 1
    out['decks'] = n2
    # Theorem 7 of the companion paper on hand distributions, suits and bets: hands without ties and the n-card deck
    n3 = n4 = 0
    for _ in range(200):
        K = rng.randint(3, 10)
        f, g = [Fr(0)] * K, [Fr(0)] * K
        for x in range(K):
            (f if rng.random() < 0.5 else g)[x] = Fr(rng.randint(1, 5))
        if sum(f) == 0 or sum(g) == 0: continue
        f, g = [v / sum(f) for v in f], [v / sum(g) for v in g]
        bets = sorted({Fr(rng.randint(1, 12), rng.randint(1, 4)) for _ in range(rng.randint(1, 4))})
        val = gvn_laws.W0(f, g) + gvn_bets.solve_laws(f, g, bets)[0]
        v = lp_multi([[float(f[i] * g[j]) for j in range(K)] for i in range(K)], signs(K), [float(b) for b in bets])
        assert abs(float(val) - v) < 1e-8
        n3 += 1
    for _ in range(150):
        n = rng.randint(2, 14)
        bets = sorted({Fr(rng.randint(1, 12), rng.randint(1, 4)) for _ in range(rng.randint(1, 4))})
        val = gvn_bets.solve_deck(n, bets)[0]
        w = [[0.0 if i == j else 1.0 for j in range(n)] for i in range(n)]
        assert abs(float(val) - lp_multi(w, signs(n), [float(b) for b in bets])) < 1e-7
        n4 += 1
    out['bets_laws'], out['bets_deck'] = n3, n4
    # with ties the family of Theorem 7 of the companion paper on hand distributions, suits and bets can fail
    for _ in range(4000):
        K = rng.randint(2, 4)
        f, g = gvn_laws.random_law(K, rng), gvn_laws.random_law(K, rng)
        bets = sorted({Fr(rng.randint(1, 6)) for _ in range(2)})
        if len(bets) < 2: continue
        one = gvn_laws.W0(f, g) + gvn_bets.one_parameter_with_ties(f, g, bets)
        v = lp_multi([[float(f[i] * g[j]) for j in range(K)] for i in range(K)], signs(K), [float(b) for b in bets])
        if float(one) - v > 1e-6:
            out['tie_example'] = dict(f=[str(x) for x in f], g=[str(x) for x in g], bets=[str(b) for b in bets],
                                      one_parameter=str(one), value=round(v, 6))
            break
    out['seconds'] = round(time.time() - t0)
    json.dump(out, open('data/lp.json', 'w'), indent=1)
    print(out)
