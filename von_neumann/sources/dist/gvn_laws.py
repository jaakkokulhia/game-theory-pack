#!/usr/bin/env python3
"""Von Neumann poker with independent hands of arbitrary distributions (Theorem 2 and Corollary 3).
Python 3, standard library only; exact arithmetic for discrete distributions.

Discrete laws live on the ranks 0..K-1 (higher wins, equal ranks tie): f[x] = P(X = x) for the
first player, g[y] = P(Y = y) for the second.  Ante 1, bet b; payoffs are to the first player.
    python3 gvn_laws.py        checks Theorem 2 on random laws and writes data/laws.json"""
import json, random, sys, time
from fractions import Fraction as Fr


def tails(g):
    """s[x] = G(>x) and e[x] = G({x})."""
    s = [Fr(0)] * len(g)
    for x in range(len(g) - 2, -1, -1):
        s[x] = s[x + 1] + g[x + 1]
    return s, list(g)


def W0(f, g):
    """E sign(X - Y): what the first player wins if he never bets."""
    return sum(f[x] * g[y] * ((x > y) - (x < y)) for x in range(len(f)) for y in range(len(g)))


def Delta(g, b, C):
    """Theorem 2: the gain of betting over checking, per rank, against the strategy gamma_C that
    calls with the best hands of total probability C."""
    s, e = tails(g)
    out = []
    for x in range(len(g)):
        m = 2 * s[x] + e[x]
        if C <= s[x]:
            out.append(m - (b + 2) * C)
        elif C <= s[x] + e[x]:
            out.append(m - (b + 1) * s[x] - C)
        else:
            out.append(b * (C - m))
    return out


def slopes(g, b, C):
    """Left and right derivatives of Delta_C(x) in C."""
    s, e = tails(g)
    out = []
    for x in range(len(g)):
        lo, hi = s[x], s[x] + e[x]
        out.append((Fr(-(b + 2) if C <= lo else (-1 if C <= hi else b)),
                    Fr(-(b + 2) if C < lo else (-1 if C < hi else b))))
    return out


def U(f, g, b, C):
    return sum(f[x] * max(Fr(0), d) for x, d in enumerate(Delta(g, b, C)))


def solve(f, g, b):
    """The value W0 + min U and the interval [lo, hi] of minimisers of the convex function U."""
    s, e = tails(g)
    pts = {Fr(0), Fr(1)}
    for x in range(len(g)):
        m = 2 * s[x] + e[x]
        pts |= {s[x], s[x] + e[x], m / (b + 2), m, m - (b + 1) * s[x]}
    pts = sorted(p for p in pts if 0 <= p <= 1)
    vals = [U(f, g, b, c) for c in pts]
    mn = min(vals)
    arg = [c for c, v in zip(pts, vals) if v == mn]
    return W0(f, g) + mn, arg[0], arg[-1]


def gamma(g, C):
    """gamma_C: calling probabilities per rank."""
    gam, left = [Fr(0)] * len(g), Fr(C)
    for y in range(len(g) - 1, -1, -1):
        if g[y] > 0:
            t = min(g[y], left)
            gam[y] = t / g[y]
            left -= t
    return gam


def beta(f, g, b, C):
    """An optimal strategy of the first player for a minimiser C (proof of Theorem 2): bet where
    Delta_C > 0, and add indifferent ranks until C is a best reply."""
    d, sl, K = Delta(g, b, C), slopes(g, b, C), len(f)
    bet = [Fr(1) if d[x] > 0 else Fr(0) for x in range(K)]
    Z = [x for x in range(K) if d[x] == 0 and f[x] > 0]
    dm = sum(f[x] * bet[x] * sl[x][0] for x in range(K))
    dp = sum(f[x] * bet[x] * sl[x][1] for x in range(K))
    if dp < 0 and C < 1:
        for x in sorted(Z, reverse=True):
            if sl[x][1] > 0 and dp < 0:
                bet[x] = min(Fr(1), -dp / (f[x] * sl[x][1]))
                dp += bet[x] * f[x] * sl[x][1]
    elif dm > 0 and C > 0:
        for x in sorted(Z):
            if sl[x][0] < 0 and dm > 0:
                bet[x] = min(Fr(1), dm / (f[x] * -sl[x][0]))
                dm += bet[x] * f[x] * sl[x][0]
    return bet


def guarantee1(f, g, b, bet):
    """The least the first player wins with the betting probabilities bet (the second player
    calls exactly where calling lowers his winnings)."""
    K = len(f)
    s, e = tails(g)
    tot = W0(f, g) + sum(f[x] * bet[x] * (2 * s[x] + e[x]) for x in range(K))
    for y in range(K):
        z = (b * sum(f[x] * bet[x] for x in range(y + 1, K))
             - (b + 2) * sum(f[x] * bet[x] for x in range(y)) - f[y] * bet[y])
        tot += g[y] * min(Fr(0), z)
    return tot


def guarantee2(f, g, b, gam):
    """The most the first player wins against the calling probabilities gam."""
    K = len(g)
    tot = W0(f, g)
    for x in range(K):
        d = (2 * sum(g[x + 1:]) + g[x] * (1 - gam[x]) + b * sum(g[y] * gam[y] for y in range(x))
             - (b + 2) * sum(g[y] * gam[y] for y in range(x + 1, K)))
        tot += f[x] * max(Fr(0), d)
    return tot


def power_law(rho, b):
    """Corollary 3 for F = G^rho (hands without atoms): the level C, the levels of G below which
    the first player bluffs, above which he bets for value and above which the second player
    calls, what betting adds, and the value.  Floating point; bisection."""
    slope = lambda C: (b + 2) * max(0.0, 1 - (b + 2) * C / 2) ** rho - b * (1 - (1 - C / 2) ** rho)
    lo, hi = 0.0, 2 / (b + 2)
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if slope(mid) > 0 else (lo, mid)
    C, t2 = lo, 1 - lo / 2
    gain = (2 * (1 - (b + 2) * C / 2) ** (rho + 1) / (rho + 1)
            + b * ((C - 2) * (1 - t2 ** rho) + 2 * rho * (1 - t2 ** (rho + 1)) / (rho + 1)))
    return dict(rho=rho, b=b, C=C, bluff_below=1 - (b + 2) * C / 2, value_above=1 - C / 2, call_above=1 - C,
                gain=gain, V=(rho - 1) / (rho + 1) + gain)


def random_law(K, rng):
    v = [rng.choice([0, 1, 1, 2, 3, 5]) for _ in range(K)]
    if sum(v) == 0:
        v[rng.randrange(K)] = 1
    return [Fr(a, sum(v)) for a in v]


if __name__ == '__main__':
    t0 = time.time()
    rng = random.Random(2026)
    cases, frac1, frac2, pure_both = 6000, 0, 0, 0
    for _ in range(cases):
        K = rng.randint(2, 9)
        f, g = random_law(K, rng), random_law(K, rng)
        b = Fr(rng.choice([1, 2, 3, 1, 5, 7]), rng.choice([1, 2, 3]))
        val, lo, hi = solve(f, g, b)
        for C in {lo, hi, (lo + hi) / 2}:
            assert guarantee2(f, g, b, gamma(g, C)) == val
            assert guarantee1(f, g, b, beta(f, g, b, C)) == val
        k1 = sum(1 for x in range(K) if f[x] > 0 and 0 < beta(f, g, b, lo)[x] < 1)
        k2 = sum(1 for y in range(K) if g[y] > 0 and 0 < gamma(g, lo)[y] < 1)
        assert k1 <= 1 and k2 <= 1
        frac1 += k1; frac2 += k2; pure_both += (k1 == 0 and k2 == 0)
    res = dict(cases=cases, max_ranks=9, first_randomises=frac1, second_randomises=frac2,
               neither=pure_both, seconds=round(time.time() - t0))
    res['power'] = [power_law(r, b) for b in (1, 2) for r in (1 / 3, 1 / 2, 1, 2, 3)]
    for row in res['power']:                       # against Theorem 2 on a fine discretisation
        r, b, K = row['rho'], row['b'], 400
        if r in (1, 2, 3):
            g = [Fr(1, K)] * K
            f = [Fr((x + 1) ** r - x ** r, K ** r) for x in range(K)]
            row['discrete'] = float(solve(f, g, Fr(b))[0])
    json.dump(res, open('data/laws.json', 'w'), indent=1)
    print(res)
