#!/usr/bin/env python3
"""Numerical check of the dimensions in Theorem 24 and in the remark after Corollary 25 (Kuhn poker
with n cards and a bet of beta chips). Floating point: linear programmes solved with HiGHS through
SciPy. Run: python3 kuhn_faces.py      (writes kuhn_faces.json)
For each deck size, the set of optimal strategies of each player is a polytope. The programme finds
the value by a linear programme, then points of this polytope that minimise and maximise each
probability and random linear functions, and takes the dimension of the affine hull of the points
found (singular values of their differences above 1e-6). It then minimises and maximises along each
direction orthogonal to that hull, adding points until no such direction has a positive extent
(above 1e-7), so that the hull is that of the polytope."""
import json
from math import floor

import numpy as np
from scipy.optimize import linprog

RNG = np.random.default_rng(2026)
CASES = [(1.0, n) for n in range(3, 31)] + [(0.5, n) for n in range(40, 48)] \
    + [(2.0, n) for n in range(15, 26)] + [(3.0, n) for n in range(15, 23)]


def maps(n, b):
    """x = (B_1..B_n, K_1..K_n, F_1..F_n), y = (gamma_1..gamma_n, eta_1..eta_n); Lemma 1."""
    c = np.arange(1, n + 1)
    lt = np.tril(np.ones((n, n)), -1)        # lt[i, j] = 1 if j < i
    gt = lt.T
    u0 = np.concatenate([np.full(n, n - 1.0), 2 * c - n - 1.0, 2 * c - n - 1.0])
    Z = np.hstack([b * gt - (2 + b) * lt, np.zeros((n, 2 * n))])
    W = np.hstack([np.zeros((n, n)), b * (gt - lt), -2 * gt])
    WB = (np.full(n, n - 1.0), np.hstack([b * lt - (2 + b) * gt, np.zeros((n, n))]))
    WK = (2 * c - n - 1.0, np.hstack([np.zeros((n, n)), b * (lt - gt)]))
    WF = (2 * c - n - 1.0, np.hstack([np.zeros((n, n)), -2 * lt]))
    return u0, Z, W, (WB, WK, WF)


def first_lp(n, b):
    """His guarantee as a linear programme in (x, p, q): p_d <= min(0, z_d), q_d <= min(0, w_d)."""
    u0, Z, W, _ = maps(n, b)
    obj = np.concatenate([u0, np.ones(2 * n)])
    S = np.zeros((n, 5 * n))
    for i in range(n):
        S[i, [i, n + i, 2 * n + i]] = 1
    P = np.zeros((n, 5 * n)); P[:, :3 * n] = -Z; P[:, 3 * n:4 * n] = np.eye(n)
    Q = np.zeros((n, 5 * n)); Q[:, :3 * n] = -W; Q[:, 4 * n:] = np.eye(n)
    bounds = [(0, 1)] * (3 * n) + [(None, 0)] * (2 * n)
    return obj, S, np.vstack([P, Q]), bounds


def second_lp(n, b):
    """The most he can win against y, as a linear programme in (y, s): s_c >= W_a(c; y)."""
    _, _, _, Ws = maps(n, b)
    rows, rhs = [], []
    for const, M in Ws:
        R = np.zeros((n, 3 * n)); R[:, :2 * n] = M; R[:, 2 * n:] = -np.eye(n)
        rows.append(R); rhs += list(-const)
    obj = np.concatenate([np.zeros(2 * n), np.ones(n)])
    return obj, np.vstack(rows), np.array(rhs), [(0, 1)] * (2 * n) + [(None, None)] * n


def directions(d, k):
    """The 2d coordinate directions, to reach the extreme value of every probability, and k random ones."""
    for i in range(d):
        for sign in (1.0, -1.0):
            c = np.zeros(d)
            c[i] = sign
            yield c
    for _ in range(k):
        yield RNG.normal(size=d)


def hull_dim(solve, d, k):
    """Dimension of a polytope given by solve(c), which returns a point minimising c.x on it. Start
    from the points for the coordinate directions and k random ones; then, while some direction
    orthogonal to the affine hull of the points found has a positive extent on the polytope, add
    the two points at which it is least and largest."""
    pts = [solve(c) for c in directions(d, k)]
    while True:
        P = np.array(pts)
        U, s, Vt = np.linalg.svd(P[1:] - P[0])
        r = int((s > 1e-6).sum())
        added = False
        for v in Vt[r:]:
            lo, hi = solve(v), solve(-v)
            if (hi - lo) @ v > 1e-7:
                pts += [lo, hi]
                added = True
        if not added:
            return r


def dims(n, b, k=None):
    k = k or 5 * n
    obj, S, A, bnds = first_lp(n, b)
    V = -linprog(-obj, A_ub=A, b_ub=np.zeros(2 * n), A_eq=S, b_eq=np.ones(n), bounds=bnds,
                 method='highs').fun
    A1, b1 = np.vstack([A, -obj]), np.concatenate([np.zeros(2 * n), [-(V - 1e-9)]])

    def solve1(c):
        return linprog(np.concatenate([c, np.zeros(2 * n)]), A_ub=A1, b_ub=b1, A_eq=S, b_eq=np.ones(n),
                       bounds=bnds, method='highs').x[:3 * n]
    d1 = hull_dim(solve1, 3 * n, k)
    obj2, A2, r2, bnds2 = second_lp(n, b)
    A2b, r2b = np.vstack([A2, obj2]), np.concatenate([r2, [V + 1e-9]])

    def solve2(c):
        return linprog(np.concatenate([c, np.zeros(n)]), A_ub=A2b, b_ub=r2b, bounds=bnds2,
                       method='highs').x[:2 * n]
    d2 = hull_dim(solve2, 2 * n, k)
    return V, d1, d2


def predicted(n, b):
    m = n - 1
    lam, mu, nu = 2 * m / (2 + b), b * m / ((1 + b) * (2 + b)), m / (1 + b)
    fl = lambda t: floor(t + 1e-9)
    d1, d2 = fl(mu) + 1, n - fl(nu)
    eps = lambda t: 1 if abs(t - round(t)) < 1e-9 else -1
    return n - 2 + eps(mu) + eps(nu), d2 - d1 - 1


if __name__ == '__main__':
    out = []
    for b, n in CASES:
        V, d1, d2 = dims(n, b)
        p1, p2 = predicted(n, b)
        out.append(dict(bet=b, n=n, first=d1, second=d2, first_pred=p1, second_pred=p2))
        print(f'bet {b:g} n {n:2d}: first {d1} (formula {p1}), second {d2} (formula {p2})'
              + ('' if (d1, d2) == (p1, p2) else '   DIFFERENT'))
    with open('kuhn_faces.json', 'w') as fh:
        json.dump(out, fh, indent=1)
    bad = [o for o in out if (o['first'], o['second']) != (o['first_pred'], o['second_pred'])]
    print('all agree' if not bad else f'{len(bad)} differ')
