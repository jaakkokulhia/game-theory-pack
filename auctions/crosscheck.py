#!/usr/bin/env python3
"""Independent count of the pure equilibria of the all-pay auction with two bidders for x <= 8,
written separately from allpay2.py (Part II of
'Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous Benchmarks').
Python 3 with NumPy:      python3 crosscheck.py      (writes crosscheck.json)
By Lemma 11 every pure equilibrium uses nondecreasing functions with beta(0) = 0 and beta(v) <= v.
For each such function g of the rival, the payoffs v W(b) - 2 S b of all values and all bids are
formed at once, and every function f of the same kind is tested as a best reply to g; a pair is an
equilibrium when each function is a best reply to the other.  Integer arithmetic throughout."""
import json
import os
import time

import numpy as np


def functions(x):
    """the nondecreasing maps with beta(0) = 0 and beta(v) <= v, one per row"""
    rows = [(0,)]
    for v in range(1, x + 1):
        rows = [r + (b,) for r in rows for b in range(r[-1], v + 1)]
    return np.array(rows, dtype=np.int64)


def best_reply_matrix(F, x, rule):
    """M[i, j] is True when F[i] is a best reply, at every value, to a rival who bids F[j]"""
    n, S = F.shape
    values = np.arange(S, dtype=np.int64)
    bids = np.arange(S, dtype=np.int64)
    M = np.zeros((n, n), dtype=bool)
    for j in range(n):
        c = np.bincount(F[j], minlength=S).astype(np.int64)
        L = np.concatenate(([0], np.cumsum(c)[:-1]))
        W = 2 * L + c if rule == 'fair' else 2 * L
        P = values[:, None] * W[None, :] - 2 * S * bids[None, :]      # P[v, b]
        best = P.max(axis=1)
        M[:, j] = (P[values[None, :], F] == best[None, :]).all(axis=1)
    return M


def main():
    t0 = time.time()
    X = 8
    out = {'xmax': X, 'functions': [], 'counts': {}, 'dominated': {}, 'symmetric': {}, 'lists': {}}
    for x in range(0, X + 1):
        out['functions'].append(len(functions(x)))
    for rule in ('fair', 'lost'):
        cnt, dom, sym, lists = [], [], [], []
        for x in range(0, X + 1):
            F = functions(x)
            M = best_reply_matrix(F, x, rule)
            E = M & M.T                          # E[i, j]: (F[i], F[j]) is an equilibrium
            # d[i]: the function F[i] bids its value at some value v >= 1
            d = (F[:, 1:] == np.arange(1, x + 1)[None, :]).any(axis=1)
            pairs = np.argwhere(E)
            cnt.append(int(len(pairs)))
            dom.append(int(sum(1 for i, j in pairs if d[i] or d[j])))
            sym.append(int(np.trace(E)))
            lists.append(sorted([F[i].tolist(), F[j].tolist()] for i, j in pairs))
        out['counts'][rule], out['dominated'][rule], out['symmetric'][rule] = cnt, dom, sym
        out['lists'][rule] = lists
        print(f'ties {rule}: equilibria for x = 0..{X}: {cnt}; with a bid equal to the value: {dom}; '
              f'symmetric: {sym}')
    out['seconds'] = round(time.time() - t0)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'crosscheck.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print(f'Done in {out["seconds"]} seconds.')


if __name__ == '__main__':
    main()
