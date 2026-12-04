#!/usr/bin/env python3
"""Von Neumann poker with one raise on the n-card deck (Theorem 8 and Corollary 9): ante 1; the
first player checks or bets B; the second folds, calls or raises by R more; after a raise the
first player folds or calls.  Plans of the first player per card: 0 check, 1 bet and fold to a
raise, 2 bet and call a raise; of the second: 0 fold, 1 call, 2 raise.  Rational B and R; exact
whole-number arithmetic (NumPy), the payoffs being multiplied by a common denominator.
    python3 gvn_raise.py       writes data/raise.json"""
import itertools, json, random, sys, time
from fractions import Fraction as Fr
from math import lcm
import numpy as np


def cut_points(B, R):
    """The cut points a < b < c (first player) and d < e < f (second player) of the continuous
    game with uniform hands (Ferguson, Ferguson and Gawargy 2007); its value is a."""
    B, R = Fr(B), Fr(R)
    P = 2 + 2 * B + R
    D = B * (4 + B) * P * P + (1 + B) * (2 + B) ** 2 * R
    a = B * B * P * P / ((1 + B) * D)
    return (a, 1 - (2 + B) / B * a, 1 - 2 * B * (2 + B) * P / D,
            B / (2 + B) + 2 * a / (2 + B), B / (1 + B) - a, 1 - B * (2 + B) * P / D)


def profile(n, cuts):
    """Cards 1..n as indices 0..n-1.  First player: bet-fold on [0,a) and [b,c), check on [a,b),
    bet-call on [c,n).  Second player: fold on [0,d), raise on [d,e) and [f,n), call on [e,f)."""
    a, b, c, d, e, f = cuts
    s1, s2 = np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64)
    s1[:a] = 1; s1[b:c] = 1; s1[c:] = 2
    s2[d:e] = 2; s2[e:f] = 1; s2[f:] = 2
    return s1, s2


def payoffs(n, B, R, s1, s2):
    """U[k][x]: the first player's winnings with plan k and card x against s2, summed over her
    cards; V[k][y]: his winnings when her card y takes plan k against s1 (she minimises).  Both
    are multiplied by q, the common denominator of B and R, which is returned as well."""
    q = lcm(Fr(B).denominator, Fr(R).denominator)
    one, call, rais = q, q + int(B * q), q + int(B * q) + int(R * q)
    idx = np.arange(n)
    below = lambda v: np.concatenate([[0], np.cumsum(v)[:-1]])       # cards below, own excluded
    f, c, r = (s2 == 0).astype(np.int64), (s2 == 1).astype(np.int64), (s2 == 2).astype(np.int64)
    sc = 2 * below(c) - (c.sum() - c)                                # called cards below minus above
    sr = 2 * below(r) - (r.sum() - r)
    U = np.stack([one * (2 * idx - (n - 1)), one * (f.sum() - f) + call * sc - call * (r.sum() - r),
                  one * (f.sum() - f) + call * sc + rais * sr])
    bf, bl = (s1 == 1).astype(np.int64), (s1 == 2).astype(np.int64)
    bb = bf + bl
    up = lambda v: (v.sum() - v) - 2 * below(v)                      # his cards above minus below
    V = np.stack([one * (bb.sum() - bb), call * up(bb), -call * (bf.sum() - bf) + rais * up(bl)])
    return U, V, q


def is_equilibrium(n, B, R, cuts):
    s1, s2 = profile(n, cuts)
    U, V, q = payoffs(n, B, R, s1, s2)
    idx = np.arange(n)
    return bool((U[s1, idx] == U.max(0)).all() and (V[s2, idx] == V.min(0)).all())


def total(n, B, R, cuts):
    s1, s2 = profile(n, cuts)
    U, _, q = payoffs(n, B, R, s1, s2)
    return Fr(int(U[s1, np.arange(n)].sum()), q)


def strict(n, cuts):
    a, b, c, d, e, f = cuts
    return 0 < a < d < e < b < c < f < n


def conditions(n, B, R, cuts):
    """Theorem 8: the three equations and the three inequalities."""
    a, b, c, d, e, f = cuts
    P = 2 + 2 * B + R
    return ((2 + B) * a == B * (n - b) and 2 * (1 + B) * (c - b) == R * (n - c) and P * (e - d) == R * (n - f)
            and abs(2 * f - c - n) <= 1 and 0 <= (2 + B) * d - B * n - 2 * a <= 2
            and abs(B * (2 * b - n - d) - 2 * (1 + B) * (e - d)) <= B)


def predicted_total(n, B, R, cuts):
    a, b, c, d, e, f = cuts
    return a * (2 * n - 1) - a * a / cut_points(B, R)[0] + R * Fr((2 * f - c - n) ** 2, 4)


def solutions(n, B, R):
    """All cut points in strict order that satisfy the conditions of Theorem 8."""
    P = 2 + 2 * B + R
    out = set()
    for a in range(1, n):
        tk = (2 + B) * a / B                           # the number of his betting cards above b
        kap = 2 * (1 + B) * tk / P                     # of these, those that call a raise
        if tk.denominator != 1 or kap.denominator != 1 or tk >= n: continue
        b, c, kap = n - int(tk), n - int(kap), int(kap)
        for v in {(kap - 1) // 2, kap // 2, (kap + 1) // 2, (kap + 2) // 2}:
            rho = R * v / P
            if v < 1 or abs(kap - 2 * v) > 1 or rho.denominator != 1: continue
            for d in range(a + 1, b):
                cuts = (a, b, c, d, d + int(rho), n - v)
                if strict(n, cuts) and conditions(n, B, R, cuts): out.add(cuts)
    return sorted(out)


def equation_solutions(n, B, R):
    """All cut points in strict order that satisfy the three equations of Theorem 8, whether or
    not they satisfy the inequalities."""
    P = 2 + 2 * B + R
    out = []
    for a in range(1, n):
        tk = (2 + B) * a / B
        kap = 2 * (1 + B) * tk / P
        if tk.denominator != 1 or kap.denominator != 1 or tk >= n: continue
        b, c = n - int(tk), n - int(kap)
        for v in range(1, int(kap)):
            rho = R * v / P
            if rho.denominator != 1: continue
            out += [(a, b, c, d, d + int(rho), n - v) for d in range(a + 1, b - int(rho))]
    return [cuts for cuts in out if strict(n, cuts)]


def search(n, B, R, width=2):
    """Equilibria of the form of profile() with cut points within `width` of the continuous ones."""
    base = [round(float(t * n)) for t in cut_points(B, R)]
    found = []
    for cuts in itertools.product(*[range(max(0, v - width), min(n, v + width) + 1) for v in base]):
        if cuts[0] <= cuts[1] <= cuts[2] and cuts[3] <= cuts[4] <= cuts[5] and is_equilibrium(n, B, R, cuts):
            found.append(cuts)
    return found


if __name__ == '__main__':
    t0 = time.time()
    rng = random.Random(5)
    res = {}
    # Theorem 8: every solution of the conditions is an equilibrium with the predicted total, and
    # cut points in strict order next to a solution, or chosen at random, form an equilibrium
    # exactly when they satisfy the conditions
    pairs = [(Fr(2), Fr(6)), (Fr(1), Fr(2)), (Fr(1), Fr(4)), (Fr(1), Fr(8)), (Fr(2), Fr(3)), (Fr(1, 2), Fr(1)),
             (Fr(3, 2), Fr(2)), (Fr(1, 2), Fr(3)), (Fr(4), Fr(2)), (Fr(2, 3), Fr(4, 3))]
    nmax, sols, near, near_hits, sizes = 150, 0, 0, 0, {}
    for B, R in pairs:
        ns = []
        for n in range(4, nmax + 1):
            found = solutions(n, B, R)
            if found: ns.append(n)
            for cuts in found:
                assert is_equilibrium(n, B, R, cuts) and total(n, B, R, cuts) == predicted_total(n, B, R, cuts)
                sols += 1
                for k in range(6):
                    for step in (-1, 1):
                        other = tuple(x + step * (i == k) for i, x in enumerate(cuts))
                        if strict(n, other):
                            assert is_equilibrium(n, B, R, other) == conditions(n, B, R, other)
                            near += 1; near_hits += conditions(n, B, R, other)
        sizes[f'{B},{R}'] = ns
        print(B, R, ns, round(time.time() - t0), flush=True)
    # all cut points that satisfy the three equations, with or without the inequalities
    eqs = eq_hits = 0
    for B, R in pairs:
        for n in range(4, 73):
            for cuts in equation_solutions(n, B, R):
                assert is_equilibrium(n, B, R, cuts) == conditions(n, B, R, cuts)
                eqs += 1; eq_hits += conditions(n, B, R, cuts)
    print(eqs, eq_hits, 'with the three equations', round(time.time() - t0), flush=True)
    rand = rand_hits = 0
    for _ in range(200000):
        B, R = rng.choice(pairs)
        n = rng.randint(8, 60)
        x = sorted(rng.sample(range(1, n), 6))
        cuts = (x[0], x[3], x[4], x[1], x[2], x[5])
        assert strict(n, cuts) and is_equilibrium(n, B, R, cuts) == conditions(n, B, R, cuts)
        rand += 1; rand_hits += conditions(n, B, R, cuts)
    res['theorem'] = dict(pairs=len(pairs), nmax=nmax, solutions=sols, neighbours=near, neighbour_solutions=near_hits,
                          equations=eqs, equation_solutions=eq_hits, equations_nmax=72,
                          random=rand, random_solutions=rand_hits, sizes=sizes)
    # Corollary 9: n = N r and n = N r + 1 for the multiples of the common denominator N
    rows = []
    cand = [(Fr(B), Fr(R)) for B in range(1, 5) for R in range(1, 11)]
    cand += [(Fr(1, 2), Fr(1)), (Fr(1, 2), Fr(2)), (Fr(1, 2), Fr(3)), (Fr(3, 2), Fr(1)), (Fr(3, 2), Fr(2)), (Fr(3, 2), Fr(3)),
             (Fr(2, 3), Fr(4, 3)), (Fr(1, 3), Fr(1)), (Fr(5, 2), Fr(5)), (Fr(1), Fr(1, 2)), (Fr(2), Fr(1, 2)), (Fr(1), Fr(3, 2))]
    for B, R in cand:
        th = cut_points(B, R)
        N = lcm(*[t.denominator for t in th])
        if N > 4000: continue
        for r in (1, 2, 3):
            nu = N * r
            base = tuple(int(t * nu) for t in th)
            for n, cuts in ((nu, base), (nu + 1, (base[0],) + tuple(x + 1 for x in base[1:]))):
                assert strict(n, cuts) and conditions(n, B, R, cuts) and is_equilibrium(n, B, R, cuts)
                assert total(n, B, R, cuts) == th[0] * n * (n - 1)
        rows.append(dict(B=str(B), R=str(R), N=N, value=str(th[0])))
    res['multiples'] = rows
    print(len(rows), 'pairs at the multiples of N', round(time.time() - t0), flush=True)
    # Table 5: a search near the continuous cut points, compared with Theorem 8
    res['search'] = {}
    for B, R, nmax in ((2, 6, 140), (1, 2, 120), (1, 4, 120)):
        th = cut_points(B, R)
        rows, first = [], None
        for n in range(2, nmax + 1):
            found = search(n, B, R)
            exact = solutions(n, Fr(B), Fr(R))
            if exact and first is None: first = n
            if first is not None:                    # from the first deck size of Theorem 8 on, the same sizes
                assert bool(found) == bool(exact) and all(c in found for c in exact)
            if found:
                rows.append(dict(n=n, cuts=list(found[0]), total=str(total(n, B, R, found[0]))))
        res['search'][f'{B},{R}'] = dict(nmax=nmax, cuts=[str(t) for t in th], first=first, rows=rows)
        print(B, R, first, [r['n'] for r in rows], round(time.time() - t0), flush=True)
    res['seconds'] = round(time.time() - t0)
    json.dump(res, open('data/raise.json', 'w'), indent=1)
