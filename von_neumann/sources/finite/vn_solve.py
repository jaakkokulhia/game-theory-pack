#!/usr/bin/env python3
"""Finite von Neumann poker (ante 1, bet b > 0, cards 1..n): the value, the deck sizes at which
each player can play optimally without randomising, and what randomisation is worth to each
player, from Theorems 2, 4, 6, 7, 8 and 9. Python 3, standard library only; exact arithmetic.
    python3 vn_solve.py B NMAX        (B a positive rational, for example 2 or 1/2)
prints, for n = 2..NMAX, n(n-1)V(n), the minimisers of U_n, n(n-1)(V - V1) and n(n-1)(V2 - V),
and for a whole-number bet kappa = n(n-1)V(n) - b n(n-1)/((b+1)(b+4)); it checks Theorems 2
and 6 against these numbers."""
import sys
from fractions import Fraction as F
from math import ceil, floor, gcd


def U(n, b, C):
    """The most the first player can win, summed over the deals, against the strategy that calls
    with the floor(C) highest cards and the next card with probability C-floor(C) (Lemma 21)."""
    return (sum(max(F(0), 2 * i - (b + 2) * C) for i in range(1, n))
            + b * sum(max(F(0), C - 1 - 2 * j) for j in range(n)))


def value(n, b):
    """n(n-1)V(n) and the interval [lo, hi] of minimisers of U_n (Theorem 4): U_n is convex and
    piecewise linear, so its minimum is attained at a breakpoint."""
    pts = sorted({F(0), F(n)} | {F(2 * i) / (b + 2) for i in range(1, n)}
                 | {F(k) for k in range(1, n + 1, 2)})
    vals = [U(n, b, c) for c in pts]
    m = min(vals)
    arg = [c for c, v in zip(pts, vals) if v == m]
    return m, arg[0], arg[-1]


def second_pure(n, b):
    """Theorem 6: no whole k >= 1 puts n strictly inside the interval J_k."""
    k = 1
    while True:
        tau = (k + 1) // 2
        lo = floor((b + 2) * k / 2) + 1 + b * tau / (b + 2)
        hi = ceil((b + 2) * (k + 1) / 2) + b * tau / (b + 2)
        if lo >= n:
            return True
        if lo < n < hi:
            return False
        k += 1


def first_pure(n, b):
    """Theorem 2(a): n lies within (b+2)/2 below and (b+2)/2 + 1 above a multiple of L."""
    u, v = b.numerator, b.denominator
    L = F(v) * (b + 1) * (b + 4) / gcd(u, 2)
    s = max(0, floor((n - 1) / L) - 1)
    while L * s - (b + 2) / 2 <= n:
        if n <= L * s + (b + 2) / 2 + 1:
            return True
        s += 1
    return False


def least(a, cap, b):
    """The least value of (b+1)u^2 - a u over the whole numbers 0 <= u <= cap."""
    if a <= 0 or cap == 0:
        return 0
    u = min(cap, floor(a / (2 * (b + 1))))
    return min((b + 1) * w * w - a * w for w in (u, min(cap, u + 1)))


def guarantee(n, b, p, t):
    """Lemma 24: what betting with the p lowest and the t highest cards guarantees the first
    player, summed over the deals."""
    s = b * t - (b + 2) * p
    if s >= 0:
        return p * (2 * n - 1 - p) - (b + 2) * p * t + least(s + 1, t, b)
    return p * (2 * n - 1 - p) - b * t * t + s * (n - p) + least(-s - 1, p, b)


def pure_values(n, b):
    """n(n-1) times the most each player can guarantee without randomising: V1 by Lemma 23 (two
    blocks of cards) and Lemma 24, V2 as the least U_n(C) over whole C (Theorem 8)."""
    v1 = max(guarantee(n, b, p, t) for p in range(n + 1) for t in range(n + 1 - p))
    v2 = min(U(n, b, F(C)) for C in range(n + 1))
    return v1, v2


if __name__ == '__main__':
    b, nmax = F(sys.argv[1]), int(sys.argv[2])
    for n in range(2, nmax + 1):
        m, lo, hi = value(n, b)
        pure2 = ceil(lo) <= floor(hi)            # the minimisers include a whole number
        assert pure2 == second_pure(n, b)
        v1, v2 = pure_values(n, b)
        assert (v1 == m) == first_pure(n, b) and (v2 == m) == pure2
        line = f'{n:4d}  n(n-1)V = {str(m):>10}  C* in [{lo}, {hi}]'
        line += f'  n(n-1)(V-V1) = {str(m - v1):>6}  n(n-1)(V2-V) = {str(v2 - m):>5}'
        if b.denominator == 1:
            line += f'  kappa = {m - b * n * (n - 1) / ((b + 1) * (b + 4))}'
        print(line)
