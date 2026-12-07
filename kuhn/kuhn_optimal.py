#!/usr/bin/env python3
"""All optimal strategies of Kuhn poker with n cards and a bet of beta chips (Theorem 24,
Corollary 25 and Lemma 26 of the paper). Python 3, standard library only; exact arithmetic.
Run: python3 kuhn_optimal.py     (uses kuhn_any_bet.py and kuhn_verify.py; writes kuhn_optimal.json)
Cards 1..n. First player: x(c) = (bet, check-call, check-fold) with card c; second player:
y(d) = (call, bet after a check) with card d. Payoffs are his winnings summed over the n(n-1)
deals."""
import json
import time
from fractions import Fraction as F
from math import floor

import kuhn_any_bet as ka
import kuhn_verify as kv

BETS = [F(1, 5), F(1, 2), F(2, 3), F(1), F(3, 2), F(2), F(7, 3), F(5, 2), F(3), F(4), F(5), F(6)]
SPAN = 60                                # deck sizes n1(beta) .. n1(beta) + SPAN - 1 for each bet


def mixed(n, b):
    """The strategy xo_n of Lemma 26, and its probabilities (r_L, r_M, r_H)."""
    lam, mu, nu, d0, d1, d2 = ka.params(n, b)
    M, T = d2 - d1 - 1, n - d2
    rM = (2 * M - b) / (2 * (1 + b) * M)
    rH = 1 - (2 * M - b) / (2 * (1 + b) * T)
    rL = b * T * rH / ((2 + b) * d1)
    x = []
    for c in range(1, n + 1):
        if c <= d1:
            x.append((rL, F(0), 1 - rL))
        elif c < d2:
            x.append((F(0), rM, 1 - rM))
        elif c == d2:
            x.append((F(0), F(1), F(0)))
        else:
            x.append((rH, 1 - rH, F(0)))
    return x, (rL, rM, rH)


def mixed_ok(n, b, v):
    """xo_n mixes its two actions with every card but d2, guarantees v, and against it z > 0 up to
    d1, z < 0 above d2, w < 0 below d1 and above d2 and w > 0 strictly between d1 and d2."""
    lam, mu, nu, d0, d1, d2 = ka.params(n, b)
    if d2 - d1 < 2 or d2 >= n:
        return False
    x, r = mixed(n, b)
    if not all(0 < t < 1 for t in r) or ka.least(n, b, x) != v:
        return False
    zw = ka.her_options(n, b, x)
    return (all(zw[d - 1][0] > 0 for d in range(1, d1 + 1))
            and all(zw[d - 1][0] < 0 for d in range(d2 + 1, n + 1))
            and all(zw[d - 1][1] < 0 for d in range(1, d1))
            and all(zw[d - 1][1] > 0 for d in range(d1 + 1, d2))
            and all(zw[d - 1][1] < 0 for d in range(d2 + 1, n + 1)))


def her_calls_ok(n, b, call, strict=False):
    """The conditions of Theorem 24(a) on her calls: none up to d1, all above d2,
    Gamma(d2) = mu + psi, gamma(d2) >= psi and (2+b)Gamma(c) + b Gamma(c-1) <= 2(c-1-mu) for
    d1 < c < d2 (the last two strictly if strict)."""
    lam, mu, nu, d0, d1, d2 = ka.params(n, b)
    psi = nu - floor(nu)
    G = [F(0)]
    for d in range(1, n + 1):
        G.append(G[-1] + call[d - 1])
    ok = (all(call[d - 1] == 0 for d in range(1, d1 + 1))
          and all(call[d - 1] == 1 for d in range(d2 + 1, n + 1)))
    ok = ok and G[d2] == mu + psi and (call[d2 - 1] > psi if strict else call[d2 - 1] >= psi)
    for c in range(d1 + 1, d2):
        lhs, rhs = (2 + b) * G[c] + b * G[c - 1], 2 * (c - 1 - mu)
        ok = ok and (lhs < rhs if strict else lhs <= rhs)
    return ok


def moved(n, b):
    """y_n with some of the calls with card d2 moved to card d1 + 1: an optimal strategy other than
    y_n when the conditions of Theorem 24(a) allow it."""
    lam, mu, nu, d0, d1, d2 = ka.params(n, b)
    psi = nu - floor(nu)
    y = ka.her(n, b)
    G = [F(0)]
    for d in range(1, n + 1):
        G.append(G[-1] + y[d - 1][0])
    slack = min(2 * (c - 1 - mu) - (2 + b) * G[c] - b * G[c - 1] for c in range(d1 + 1, d2))
    eps = min(slack / (4 + 4 * b), (y[d2 - 1][0] - psi) / 2, (1 - y[d1][0]) / 2)
    y = [list(v) for v in y]
    y[d1][0] += eps
    y[d2 - 1][0] -= eps
    return [tuple(v) for v in y]


if __name__ == '__main__':
    start, out = time.perf_counter(), {'bets': [str(b) for b in BETS], 'span': SPAN, 'cases': 0}
    print('1. Lemma 26 and Theorem 24 for n >= n1: xo_n is optimal, mixes as stated and makes')
    print('   z and w strict away from d1 and d2; y_n meets the conditions of Theorem 24(a) on her')
    print('   calls with strict inequalities, and y_n with some calls moved is a second optimal')
    for b in BETS:
        lo = ka.n1(b)
        for n in range(lo, lo + SPAN):
            v = ka.value(n, b)
            assert ka.least(n, b, ka.his(n, b)) == ka.most(n, b, ka.her(n, b)) == v, (b, n)
            assert mixed_ok(n, b, v), (b, n)
            yn = ka.her(n, b)
            assert her_calls_ok(n, b, [c for c, e in yn], strict=True)
            ym = moved(n, b)
            assert ym != yn and her_calls_ok(n, b, [c for c, e in ym]), (b, n)
            assert ka.most(n, b, ym) == v, (b, n)
            out['cases'] += 1
        print(f'   bet {str(b):>4}: n from {lo} to {lo + SPAN - 1}')
    print('2. Corollary 25, the bet 1 and 4 <= n <= 20: xo_n is optimal with the same properties,')
    print('   and y_n with calls moved is an optimal strategy other than y_n')
    b = F(1)
    small = []
    for n in range(4, ka.n1(b)):
        assert ka.her(n, b) == kv.her_strategy(n)
        assert mixed_ok(n, b, kv.N(n)), n
        ym = moved(n, b)
        assert ym != ka.her(n, b) and ka.most(n, b, ym) == kv.N(n), n
        small.append(n)
    out['bet1_small'] = [small[0], small[-1]]
    print(f'   every n from {small[0]} to {small[-1]} (n1 = {ka.n1(b)})')
    out['seconds'] = round(time.perf_counter() - start)
    with open('kuhn_optimal.json', 'w') as fh:
        json.dump(out, fh, indent=1)
    print(f'All checks passed ({out["cases"]} cases in part 1).')
