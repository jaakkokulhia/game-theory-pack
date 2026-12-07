#!/usr/bin/env python3
"""Checks for Part III of 'Equilibria of Discrete First-Price and All-Pay Auctions and Their
Continuous Benchmarks': the symmetric equilibrium in behavioural strategies of the all-pay auction
with two bidders when ties are lost by both bidders.
Python 3, standard library only:      python3 symeq.py      (writes symeq.json)
Values i.i.d. uniform on {0,...,x}, bids in {0,...,x}, S = x + 1.  For a symmetric strategy, c(k) is
the expected number of values that bid k and H(k) = c(0) + ... + c(k); a bidder with value v who bids
b receives U(v, b) / (2 S), where U(v, b) = 2 v H(b - 1) - 2 S b and H(-1) = 0.  The arithmetic is
exact (integers and fractions) in steps 1 to 4; logarithms are compared in floating point with a
margin of 1e-9, and step 5 runs the recursion in floating point for large x."""
import json
import os
import sys
import time
from fractions import Fraction as F
from math import ceil, floor, isqrt, log


# ---------------------------------------------------------------- the recursion of Theorem 16

def phi(a, S):
    """min{f > a : floor(f) (f - a) >= S}: with v the least integer >= max(1, floor(a)) such that
    v (v + 1 - a) > S, it is max(v, a + S/v)"""
    v = max(1, floor(a))
    while v * (v + 1 - a) <= S:
        v += 1
    return max(F(v), a + F(S, v))


def numbers(x):
    """H(0), ..., H(T) of the symmetric equilibrium: H(k) = min(S, phi(H(k-1))), H(-1) = 0"""
    S = x + 1
    H, a = [], F(0)
    while a < S:
        a = min(F(S), phi(a, S))
        H.append(a)
    return H


def strategy(x, H):
    """the sorted strategy: the value v makes the bid k with probability |[v, v+1) n [H(k-1), H(k))|"""
    sigma = [dict() for _ in range(x + 1)]
    lo = F(0)
    for k, hi in enumerate(H):
        v = floor(lo)
        while v < hi:
            p = min(hi, F(v + 1)) - max(lo, F(v))
            if p > 0:
                sigma[v][k] = p
            v += 1
        lo = hi
    return sigma


def payoffs(x, H, v):
    """U(v, b) for b = 0..x against the strategy with the numbers H"""
    S = x + 1
    below = [F(0)] + list(H) + [F(S)] * (S - len(H))          # below[b] = H(b - 1)
    return [2 * v * below[b] - 2 * S * b for b in range(S)]


# ---------------------------------------------------------------- floating point, for large x

def numbers_float(x):
    S = x + 1
    H, a = [], 0.0
    while a < S:
        v = max(1, int(a))
        g = int((a + (a * a + 4.0 * S) ** 0.5) / 2) - 2      # close to the root of v (v + 1 - a) = S
        v = max(v, g)
        while v * (v + 1 - a) <= S:
            v += 1
        a = min(float(S), max(float(v), a + S / v))
        H.append(a)
    return H


def summary(x, H):
    """T, the expected payment E of a bidder, and the range of H(k)^2/S - (2k - (1/2) ln k), 1 <= k < T"""
    S = x + 1
    T = len(H) - 1
    E = T - sum(float(h) for h in H[:-1]) / S
    dev = [float(H[k]) ** 2 / S - (2 * k - 0.5 * log(k)) for k in range(1, T)]
    return T, E, (min(dev) if dev else None), (max(dev) if dev else None)


def main():
    t0 = time.time()
    out = {}
    EPS = 1e-9

    print('1. Lemma 15: the function phi')
    n15 = 0
    for S in range(1, 31):
        x = S - 1
        for i in range(0, 12 * S):
            a = F(i, 12)
            f = phi(a, S)
            assert f > a
            assert (ceil(f) - 1) * (f - a) <= S <= floor(f) * (f - a), (S, a)        # part (a)
            for g in [a + (f - a) * F(j, 40) for j in range(1, 40)] + [f - F(1, 10 ** 6)]:
                if a < g < f:
                    assert floor(g) * (g - a) < S, (S, a, g)                         # f is the minimum
            for g in [f + F(j, 7) for j in range(1, 30)]:
                assert (ceil(g) - 1) * (g - a) > S or g <= 1, (S, a, g)              # uniqueness in (a)
            if f.denominator != 1:
                assert f == a + F(S, floor(f))                                       # part (b)
            assert (f >= S) == (x * (S - a) <= S), (S, a)                            # part (c)
            n15 += 1
    out['phi_cases'], out['phi_S'] = n15, 30
    print(f'   {n15} pairs (S, a) with S <= 30 and 12 a an integer')

    print('2. Theorem 16: the strategy defined by the recursion is a symmetric equilibrium')
    X1 = 300
    pure, tops, nbest = [], [], 0
    for x in range(0, X1 + 1):
        S = x + 1
        H = numbers(x)
        T = len(H) - 1
        assert H[-1] == S and T <= x and all(H[k] > H[k - 1] for k in range(1, T + 1))
        c = [H[0]] + [H[k] - H[k - 1] for k in range(1, T + 1)]
        sigma = strategy(x, H)
        assert all(sum(s.values()) == 1 for s in sigma)
        assert [sum(s.get(k, 0) for s in sigma) for k in range(T + 1)] == c
        for v in range(S):                                       # best replies, against every bid
            pay = payoffs(x, H, v)
            top = max(pay)
            for k in sigma[v]:
                assert pay[k] == top, (x, v, k)
                nbest += 1
        # properties (i) to (iii) of Theorem 16, and no value bids above itself
        for k in range(T):
            assert (ceil(H[k]) - 1) * c[k] <= S <= floor(H[k]) * c[k], (x, k)
            assert c[k] > 1
        assert x * c[T] <= S
        assert all(c[k] >= c[k + 1] for k in range(T)) and c[T] > 0
        for v in range(S):
            ks = sorted(sigma[v])
            assert len(ks) <= 2 and (len(ks) == 1 or (ks[1] == ks[0] + 1 and v * c[ks[0]] == S)), (x, v)
            assert all(k <= v for k in ks)
        assert sigma[0] == {0: 1}
        if all(h.denominator == 1 for h in H):
            pure.append(x)
        tops.append(T)
    assert pure == [0, 1, 2], pure
    out['eq_xmax'], out['eq_best'], out['pure'] = X1, nbest, pure
    print(f'   x <= {X1}: {nbest} pairs (value, bid made) are best replies; pure exactly for x in {pure}')

    print('3. Theorem 17 and the inequalities of its proof, in exact arithmetic')
    X2 = 2000
    harm = [F(0)]
    for j in range(1, X2 + 2):
        harm.append(harm[-1] + F(1, j))
    gamma = [2 * j + 1 - harm[j] for j in range(X2 + 2)]          # gamma_j = 2 j + 1 - H_j (harmonic)
    part = [0.0]                                                 # part[k] = sum_{j < k} 1 / gamma_j
    for j in range(X2 + 1):
        part.append(part[-1] + float(1 / gamma[j]))
    for k in range(1, X2 + 1):
        assert part[k] <= 0.5 * log(k) + 2 - EPS, k
    dev_b, dev_T, dev_E = [9.0, -9.0], [9.0, -9.0], [9.0, -9.0]   # least and greatest deviations found
    table, nb, all_tops = {}, 0, []
    for x in range(0, X2 + 1):
        S = x + 1
        H = numbers(x)
        T = len(H) - 1
        all_tops.append(T)
        if x <= 300:
            assert T == tops[x]
        E = T - sum(H[:-1], F(0)) / S                             # expected payment of a bidder
        if x <= 12:
            table[x] = {'H': [str(h) for h in H], 'T': T, 'E': [E.numerator, E.denominator]}
        if x < 2:
            continue
        assert T >= 1
        g = [h * h / S for h in H[:-1]]                           # g_k = H(k)^2 / S, k < T
        assert 1 <= g[0] <= 1 + H[0] / S                          # (a)
        assert H[T - 1] >= x - F(1, x)
        for k in range(1, T):
            ck = H[k] - H[k - 1]
            assert g[k] >= g[k - 1] + 2 - 1 / g[k - 1]            # the lower recursion of the proof
            assert g[k] <= g[k - 1] + 2 + 2 * ck / S - 1 / g[k]   # the upper recursion of the proof
            assert g[k] >= gamma[k] and g[k] < 2 * k + 3
            d = float(g[k]) - (2 * k - 0.5 * log(k))
            assert -1 + EPS <= d <= 3.5 - EPS, (x, k, d)          # (b)
            dev_b = [min(dev_b[0], d), max(dev_b[1], d)]
            nb += 1
        dT = T - x / 2 - 0.25 * log(x)
        assert -2 + EPS < dT < 2 - EPS, (x, dT)                   # (c)
        dE = float(E) - x / 6 - 0.25 * log(x)
        dev_T = [min(dev_T[0], dT), max(dev_T[1], dT)]
        dev_E = [min(dev_E[0], dE), max(dev_E[1], dE)]
    out['bounds_xmax'], out['bounds_cases'] = X2, nb
    out['dev_b'], out['dev_T'], out['dev_E'], out['table'] = dev_b, dev_T, dev_E, table
    out['tops'] = all_tops                                        # T for x = 0..X2, for the figure
    print(f'   2 <= x <= {X2}: {nb} pairs (x, k); H(k)^2/S - (2k - ln(k)/2) in '
          f'[{dev_b[0]:.4f}, {dev_b[1]:.4f}]; T - x/2 - ln(x)/4 in [{dev_T[0]:.4f}, {dev_T[1]:.4f}]; '
          f'E - x/6 - ln(x)/4 in [{dev_E[0]:.4f}, {dev_E[1]:.4f}]', flush=True)

    print('4. Win probabilities, surplus, and the continuous equilibrium rounded down')
    X3 = 300
    for x in range(1, X3 + 1):
        S = x + 1
        H = numbers(x)
        sigma = strategy(x, H)
        below = [F(0)] + list(H)
        gross = F(0)
        for v in range(1, S):
            win = sum(p * below[k] for k, p in sigma[v].items()) / S     # probability that v wins
            assert abs(win - F(v, S)) <= F(1, v) + F(1, S), (x, v)
            gross += v * win
        gross /= S
        assert abs(gross - F(x * (2 * x + 1), 6 * S)) <= F(3, 2), x
        assert abs(F(x * (2 * x + 1), 6 * S) - F(x, 3)) <= F(1, 6)
    for x in range(2, X2 + 1):
        S = x + 1
        v = isqrt(2 * S)
        v = v - 1 if v * v == 2 * S else v                 # v = ceil(sqrt(2S)) - 1, which makes the bid 0
        assert v * v < 2 * S <= (v + 1) * (v + 1) and v <= x
        assert 2 * v * v > S, x                            # v sqrt(2S) > S: the bid 1 is better than 0
    out['surplus_xmax'] = X3
    print(f'   x <= {X3}: |P(win) - v/S| <= 1/v + 1/S and the surplus bound; 2 <= x <= {X2}: the rounded '
          f'continuous equilibrium is not an equilibrium')

    print('5. Large x, in floating point')
    for x in range(2, 301):                                # the floating-point recursion and the exact one
        Hf, He = numbers_float(x), numbers(x)
        assert len(Hf) == len(He) and all(abs(a - float(b)) < 1e-7 for a, b in zip(Hf, He)), x
    big = []
    for x in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
        T, E, lo, hi = summary(x, numbers_float(x))
        big.append({'x': x, 'T': T, 'dT': T - x / 2 - 0.25 * log(x), 'dE': E - x / 6 - 0.25 * log(x),
                    'lo': lo, 'hi': hi})
        assert -1 < lo and hi < 3.5 and abs(big[-1]['dT']) < 2
        print(f'   x = {x}: T = {T}, T - x/2 - ln(x)/4 = {big[-1]["dT"]:.3f}, '
              f'E - x/6 - ln(x)/4 = {big[-1]["dE"]:.3f}, H(k)^2/S - (2k - ln(k)/2) in [{lo:.3f}, {hi:.3f}]',
              flush=True)
    out['big'] = big
    # for the figure: g_k = H(k)^2 / S, 0 <= k < T, for x = X2 (the highest bids T are in out['tops'])
    H = numbers(X2)
    out['fig'] = {'x': X2, 'g': [float(h * h / (X2 + 1)) for h in H[:-1]]}

    out['seconds'] = round(time.time() - t0)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'symeq.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    sys.exit(main())
