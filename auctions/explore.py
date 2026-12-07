#!/usr/bin/env python3
"""The search for asymmetric equilibria reported in Part I of
'Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous Benchmarks'.
Python 3 with NumPy:      python3 explore.py      (writes explore.json)
Values i.i.d. uniform on {0,...,x}, bids in {0,...,x}; all arithmetic is in integers.
First-price auction, three bidders, fair ties: all pure equilibria in undominated strategies,
symmetric or not.  Undominated: beta(0) = beta(1) = 0 and 1 <= beta(v) <= v - 1 for v >= 2; every
bid then wins with positive probability, so equilibrium strategies are nondecreasing.
The search of the note of November 2026 for the all-pay auction with two bidders is no longer part
of this program: Theorems 9 and 10 and the programs allpay2.py and crosscheck.py replace it."""
import json
import os
import sys
import time
from itertools import product

import numpy as np


def nondecreasing(x, lo):
    """rows: nondecreasing beta with beta(0) = 0 and lo(v) <= beta(v) <= v - 1 for v >= 1"""
    rows = [[0]]
    for v in range(1, x + 1):
        rows = [r + [b] for r in rows for b in range(max(r[-1], lo(v)), max(v - 1, 0) + 1)]
    return np.array(rows, dtype=np.int64)


def below_equal(B, S):
    n = len(B)
    cnt = np.zeros((n, S + 1), dtype=np.int64)
    np.add.at(cnt, (np.repeat(np.arange(n), S), B.ravel()), 1)
    below = np.cumsum(cnt, axis=1) - cnt
    return below[:, :S], cnt[:, :S]


def optimal(win, S, allpay):
    """boolean (rows, values, bids): the bid is a best reply; win = win probability times a constant"""
    v = np.arange(S).reshape(1, S, 1)
    b = np.arange(S).reshape(1, 1, S)
    if allpay:                                         # win is the win probability times 2 S
        pay = v * win[:, None, :] - (2 * S) * b
    else:
        pay = (v - b) * win[:, None, :]
    return pay == pay.max(axis=2, keepdims=True)


# ---------------------------------------------------------------- three bidders, first price

def win3(l1, e1, l2, e2):
    """win probability times 6 S^2 against two rivals with the given counts below and at the bid"""
    return 6 * l1 * l2 + 3 * (e1 * l2 + l1 * e2) + 2 * e1 * e2


def first_price_three(x):
    S = x + 1
    B = nondecreasing(x, lambda v: 1 if v >= 2 else 0)
    index = {tuple(r): i for i, r in enumerate(B)}
    L, E = below_equal(B, S)
    found = set()
    for i in range(len(B)):
        js = np.arange(i, len(B))
        M3 = optimal(win3(L[i], E[i], L[js], E[js]), S, False)
        for t, j in enumerate(js):
            sets = [[b for b in np.flatnonzero(M3[t, v]) if (b == 0 if v <= 1 else 1 <= b <= v - 1)]
                    for v in range(S)]
            if not all(sets):
                continue
            for sel in product(*sets):
                if any(sel[v] < sel[v - 1] for v in range(1, S)):
                    continue
                k = index[tuple(sel)]
                m1 = optimal(win3(L[j:j + 1], E[j:j + 1], L[k:k + 1], E[k:k + 1]), S, False)[0]
                m2 = optimal(win3(L[i:i + 1], E[i:i + 1], L[k:k + 1], E[k:k + 1]), S, False)[0]
                if all(m1[v, B[i, v]] for v in range(S)) and all(m2[v, B[j, v]] for v in range(S)):
                    found.add(tuple(sorted((i, j, k))))
    sym = sum(1 for f in found if f[0] == f[1] == f[2])
    return len(B), len(found), sym


def main():
    t0 = time.time()
    out = {'first_price_three': {}}
    print('Three bidders, first price, fair ties: pure equilibria in undominated strategies')
    for x in range(4, 10):
        n, f, sym = first_price_three(x)
        out['first_price_three'][x] = [n, f, sym]
        print(f'   x = {x}: {n} strategies per bidder; {f} equilibria up to relabelling, {sym} symmetric',
              flush=True)
    out['seconds'] = round(time.time() - t0)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'explore.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print(f'Done in {out["seconds"]} seconds.')


if __name__ == '__main__':
    sys.exit(main())
