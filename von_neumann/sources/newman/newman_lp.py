#!/usr/bin/env python3
"""Independent check of Theorems 1 and 5 for Newman's poker with n cards and the bets 1..b: the
value by linear programming (HiGHS through SciPy), made exact by turning both players' solutions
into fractions and checking that their guarantees coincide; and the best totals of the two players
without randomisation by integer programming, against the test of newman_check.py.
Python 3 with NumPy and SciPy.   Run: python3 newman_lp.py   (writes newman_lp.json)"""
import json
import time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
import newman_check as NC


def sg(i, j):
    return 1 if i > j else -1


def first_rows(n, b):
    """Rows z[j,s] <= sum_i x[i,s] (1+s) sg(i,j) and z[j,s] <= sum_i x[i,s] (call, fold)."""
    nx, nz = n * (b + 1), n * b
    A = lil_matrix((2 * nz, nx + nz))
    r = 0
    for j in range(n):
        for s in range(1, b + 1):
            z = nx + j * b + s - 1
            A[r, z] = A[r + 1, z] = 1
            for i in range(n):
                if i != j:
                    A[r, i * (b + 1) + s] = -(1 + s) * sg(i, j)
                    A[r + 1, i * (b + 1) + s] = -1
            r += 2
    c = np.zeros(nx + nz)
    for i in range(n):
        c[i * (b + 1)] = -(2 * i - n + 1)        # checking: card i (from 0) beats i cards
    c[nx:] = -1
    return A.tocsr(), c, nx, nz


def second_rows(n, b):
    """Rows w[i] >= payoff of card i with each option against call probabilities y[j,s]."""
    ny = n * b
    A = lil_matrix((n * (b + 1), ny + n))
    rhs = np.zeros(n * (b + 1))
    r = 0
    for i in range(n):
        A[r, ny + i], rhs[r] = -1, -(2 * i - n + 1)
        r += 1
        for s in range(1, b + 1):
            A[r, ny + i], rhs[r] = -1, -(n - 1)
            for j in range(n):
                if j != i:
                    A[r, j * b + s - 1] = (1 + s) * sg(i, j) - 1
            r += 1
    c = np.r_[np.zeros(ny), np.ones(n)]
    return A.tocsr(), rhs, c, ny


def guarantee(n, b, x):                        # exact: the second player's best reply to x
    tot = sum(x[i][0] * (2 * i - n + 1) for i in range(n))
    for s in range(1, b + 1):
        for j in range(n):
            tot += min(sum(x[i][s] * (1 + s) * sg(i, j) for i in range(n) if i != j),
                       sum(x[i][s] for i in range(n) if i != j))
    return tot


def best_total(n, b, y):                        # exact: the first player's best reply to y
    return sum(max([F(2 * i - n + 1)] + [sum(y[j][s - 1] * ((1 + s) * sg(i, j) - 1) + 1
                                             for j in range(n) if j != i) for s in range(1, b + 1)])
               for i in range(n))


def exact_value(n, b):
    A, c, nx, nz = first_rows(n, b)
    E = lil_matrix((n, nx + nz))
    for i in range(n):
        for s in range(b + 1):
            E[i, i * (b + 1) + s] = 1
    r1 = linprog(c, A_ub=A, b_ub=np.zeros(2 * nz), A_eq=E.tocsr(), b_eq=np.ones(n),
                 bounds=[(0, 1)] * nx + [(None, None)] * nz, method='highs')
    A2, rhs, c2, ny = second_rows(n, b)
    r2 = linprog(c2, A_ub=A2, b_ub=rhs, bounds=[(0, 1)] * ny + [(None, None)] * n, method='highs')
    for lim in (10 ** 3, 10 ** 5, 10 ** 7, 10 ** 9):
        x = [[min(max(F(float(v)).limit_denominator(lim), F(0)), F(1)) for v in row]
             for row in r1.x[:nx].reshape(n, b + 1)]
        for row in x:
            k = max(range(b + 1), key=lambda s: row[s])
            row[k] += 1 - sum(row)
        y = [[min(max(F(float(v)).limit_denominator(lim), F(0)), F(1)) for v in row]
             for row in r2.x[:ny].reshape(n, b)]
        if min(min(r) for r in x) >= 0:
            lo, hi = guarantee(n, b, x), best_total(n, b, y)
            if lo == hi:
                return lo
    raise RuntimeError(f'not certified: n={n}, b={b}')


def best_pure(n, b):
    """Integer programmes: the first player's best guarantee and the second player's best bound
    without randomisation; the solutions found are evaluated exactly."""
    A, c, nx, nz = first_rows(n, b)
    E = lil_matrix((n, nx + nz))
    for i in range(n):
        for s in range(b + 1):
            E[i, i * (b + 1) + s] = 1
    cons = [LinearConstraint(A, -np.inf, 0), LinearConstraint(E.tocsr(), 1, 1)]
    r = milp(c, constraints=cons, integrality=np.r_[np.ones(nx), np.zeros(nz)],
             bounds=Bounds(np.r_[np.zeros(nx), np.full(nz, -np.inf)],
                           np.r_[np.ones(nx), np.full(nz, np.inf)]),
             options=dict(mip_rel_gap=0))
    S = np.rint(r.x[:nx]).reshape(n, b + 1)
    p1 = guarantee(n, b, [[F(int(v)) for v in row] for row in S])
    A2, rhs, c2, ny = second_rows(n, b)
    r = milp(c2, constraints=[LinearConstraint(A2, -np.inf, rhs)],
             integrality=np.r_[np.ones(ny), np.zeros(n)],
             bounds=Bounds(np.r_[np.zeros(ny), np.full(n, -np.inf)],
                           np.r_[np.ones(ny), np.full(n, np.inf)]),
             options=dict(mip_rel_gap=0))
    Y = np.rint(r.x[:ny]).reshape(n, b)
    p2 = best_total(n, b, [[F(int(v)) for v in row] for row in Y])
    return p1, p2


def main():
    start, out = time.perf_counter(), {}
    for b in (1, 2, 3, 4, 6):
        for n in range(2, 41):
            assert exact_value(n, b) == NC.value(n, b), (b, n)
    out['value_checked'] = [[1, 2, 3, 4, 6], 40]
    print('Theorem 1 agrees with the certified linear programmes for b = 1, 2, 3, 4, 6 and n <= 40')
    agree, single = {}, {}
    for b, N in ((1, 45), (2, 90), (3, 45), (4, 45)):
        single[b] = [[], []]
        for n in range(2, N + 1):
            T = NC.value(n, b)
            p1, p2 = best_pure(n, b)
            assert p1 <= T <= p2
            assert (p1 == T == p2) == bool(NC.pure(n, b)), (b, n)
            for i, p in enumerate((p1, p2)):
                if p == T:
                    single[b][i].append(n)
        agree[b] = N
    out['pure_checked'] = agree
    out['pure_single'] = single              # deck sizes where each player needs no randomisation
    print('pure equilibria by integer programming agree with the test of Lemma 8:', agree)
    # the correction n(n-1)(V(n,b) - V_b): period, sign, zeros and symmetry n <-> 1 - n
    corr = {}
    for b, L, ns in ((2, 41, range(2, 301)), (4, 173, range(2, 451)),
                     (3, 517, list(range(2, 120)) + list(range(519, 637)))):
        Vb = 1 - NC.u_of(b)
        assert Vb.denominator == L
        k = {n: NC.value(n, b) - n * (n - 1) * Vb for n in ns}
        assert all(k[n] == k[n + L] for n in k if n + L in k)
        assert all(v <= 0 for v in k.values())
        assert all((v == 0) == (n % L in (0, 1)) for n, v in k.items())
        assert all(k[n] == k[q] for n in k for q in k if (n + q - 1) % L == 0)
        corr[b] = [L, min(ns), max(ns), sum(1 for n in k if n + L in k)]
    out['correction'] = corr
    print('correction periodic, <= 0, zero only at n = 0, 1 and symmetric:', corr)
    out['seconds'] = round(time.perf_counter() - start)
    with open('newman_lp.json', 'w') as fh:
        json.dump(out, fh, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    main()
