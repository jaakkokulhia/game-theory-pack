#!/usr/bin/env python3
"""Newman's poker with n cards and the bets 1..b: checks of Theorem 4 (the correction
kappa_b(n) = n(n-1)(V(n,b) - V_b) has the period L_b) in exact arithmetic, using newman_check.py.
Python 3, standard library only.   Run: python3 newman_period.py   (writes newman_period.json)"""
import json
import math
import random
import time
from fractions import Fraction as F
import newman_check as NC


def period(b):                                 # L_b: the least L with L t_s whole for s = 1..b
    u = NC.u_of(b)
    return math.lcm(*[(1 - 2 * u / (s + 2)).denominator for s in range(1, b + 1)])


def G(m, b):
    """The value terms of W: sum over k of the largest gain of a bet for value (Theorem 1)."""
    tot, k = F(0), 0
    while 3 * (2 * k + 1) < m:
        y, s = m / (2 * k + 1), 1
        while s < b and (s + 2) * (s + 3) < 2 * y:
            s += 1
        tot += s * m / (s + 2) - s * (2 * k + 1)
        k += 1
    return tot


def main():
    start, out = time.perf_counter(), {}
    rng = random.Random(1)
    L = {b: period(b) for b in range(2, 7)}
    out['L'] = L
    print('L_b =', L)
    for b in range(2, 7):
        u, a = NC.u_of(b), 1 - NC.u_of(b)
        mu = 2 * u * L[b]
        assert mu.denominator == 1 and int(mu) % math.lcm(*range(3, b + 3)) == 0
        assert period(b) and NC.period(b) % L[b] == 0          # L_b divides N_b
        M = math.lcm(*range(3, b + 3))
        for r in range(1, 4):                                   # the lemma on G at full levels
            assert G(F(r * M), b) == a * (r * M) ** 2 / (4 * u), (b, r)
        for _ in range(4 if b <= 4 else 2):                     # the translation identity
            n = rng.randint(2, 40)
            m = F(rng.randint(0, 2 * n * 12), 12)
            d = NC.W(m + mu, n + L[b], b) - NC.W(m, n, b)
            assert d == a * L[b] * (2 * n + L[b] - 1), (b, n, m)
    print('translation identity and the lemma on G checked for b = 2..6')
    kap = {}
    for b in (2, 3, 4):
        Lb, Vb = L[b], 1 - NC.u_of(b)
        k = {n: NC.value(n, b) - n * (n - 1) * Vb for n in range(2, 2 * Lb + 2)}
        assert all(k[n] == k[n + Lb] for n in range(2, Lb + 2))           # periodic
        one = range(2, Lb + 2)
        assert all((k[n] == 0) == (n % Lb in (0, 1)) and k[n] <= 0 for n in one)
        assert all(k[n] == k[q] for n in one for q in one if (n + q - 1) % Lb == 0)
        kap[b] = [Lb, str(max(v for n, v in k.items() if n % Lb not in (0, 1)))]
        print(b, 'kappa over two periods: periodic, negative off n = 0, 1, symmetric;',
              'largest value off 0, 1:', kap[b][1], flush=True)
    out['kappa'] = kap
    out['seconds'] = round(time.perf_counter() - start)
    with open('newman_period.json', 'w') as fh:
        json.dump(out, fh, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    main()
