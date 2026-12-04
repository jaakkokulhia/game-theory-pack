#!/usr/bin/env python3
"""The three-player model (ante 1 each; the first player checks, and the highest card wins, or
bets b; the second and third players call or fold without seeing each other's decision).
1. The continuous model: the thresholds A, B, C of Theorem 13 to 50 digits, and the bet that is best
   for the first player.  2. Cards 1..n: equilibria in pure strategies, by exhaustive search for
   n <= 8 and, for larger n, among the profiles in which the second and third players call with
   their highest cards; every equilibrium found is confirmed by summing over all deals.
Python 3 with NumPy.   Run: python3 three_check.py   (writes three_check.json)"""
import itertools
import json
import time
from decimal import Decimal as D, getcontext
import numpy as np

getcontext().prec = 50


# ------------------------------------------------------------------ the continuous model
def thresholds(b):
    b = D(b)
    A = lambda C: max(D(0), ((b + 3) * C * C - b) / 3).sqrt()
    B = lambda C: (C + (C * C + 3).sqrt()) / 3
    F = lambda C: A(C) * (2 * b * C + 3 * C - b) - b * (1 - B(C))      # increasing in C
    lo, hi = (b / (b + 3)).sqrt(), D(1)
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if F(mid) < 0 else (lo, mid)
    C = (lo + hi) / 2
    return A(C), B(C), C


def value(b):
    A, B, C = thresholds(b)
    b = D(b)
    return (A * ((b + 3) * C * C - (b + 1)) + (B ** 3 - B) - (A ** 3 - A)
            + (b + 1) * (1 - B ** 3) - b * C * (1 - B * B) - (b + 1) * (1 - B))


def best_bet():
    lo, hi, g = D(1), D(4), (D(5).sqrt() - 1) / 2
    for _ in range(160):                       # golden-section search
        x1, x2 = hi - g * (hi - lo), lo + g * (hi - lo)
        lo, hi = (x1, hi) if value(x1) < value(x2) else (lo, x2)
    return (lo + hi) / 2


def check_continuous(b, grid=2000):
    """The gains of Theorem 13 have the stated signs on a grid (a check of the algebra)."""
    A, B, C = (float(v) for v in thresholds(b))
    for x in np.linspace(0, 1, grid + 1):
        bet = (2 * C * C - (b + 1) * (1 - C * C) if x < C else
               (3 * b + 3) * x * x - 2 * b * C * x - (b + 1))
        gain1 = bet - (3 * x * x - 1)
        assert (gain1 >= -1e-9) if (x <= A or x >= B) else (gain1 <= 1e-9), (b, x)
        z_mid = max(0.0, x - C)                                   # x plays the second player's card
        lose_val = 1 - B if x < B else 0.0
        if A <= x <= B:
            gain2 = A * (C * (b + 3) + (2 * b + 3) * z_mid - b * (1 - max(x, C))) - b * lose_val
            assert (gain2 >= -1e-9) if x > C else (abs(gain2) <= 1e-9), (b, x, gain2)
    return A < C < B


# ------------------------------------------------------------------ cards 1..n
def tables(n, b):
    i, j, k = np.meshgrid(*(np.arange(n),) * 3, indexing='ij')
    ok = (i != j) & (j != k) & (i != k)
    w = lambda cond, x, y: np.where(ok, np.where(cond, x, y), 0)
    return dict(chk=w((i > j) & (i > k), 2, -1), ff=w(True, 2, 0), cf=w(i > j, b + 2, -(b + 1)),
                fc=w(i > k, b + 2, -(b + 1)), cc=w((i > j) & (i > k), 2 * b + 2, -(b + 1)),
                call_f=w(j > i, b + 3, -b), call_c=w((j > i) & (j > k), 2 * b + 3, -b))


def gains(t, p, q2, q3):
    """Card by card: the first player's gain from betting, the second's and third's from calling
    (the second player's tables serve for the third, by symmetry)."""
    Q2, Q3 = q2[None, :, None], q3[None, None, :]
    bet = (1 - Q2) * (1 - Q3) * t['ff'] + Q2 * (1 - Q3) * t['cf'] + (1 - Q2) * Q3 * t['fc'] \
        + Q2 * Q3 * t['cc']
    g1 = (bet - t['chk']).sum(axis=(1, 2))
    P = p[:, None, None]
    g2 = (P * ((1 - Q3) * t['call_f'] + Q3 * t['call_c'])).sum(axis=(0, 2))
    R2 = q2[None, None, :]
    g3 = (P * ((1 - R2) * t['call_f'] + R2 * t['call_c'])).sum(axis=(0, 2))
    return g1, g2, g3


def best(g, x):                                # x (0/1 per card) is a best reply to the gains g
    return not np.any((g > 0) & (x == 0)) and not np.any((g < 0) & (x == 1))


def exhaustive(n, b):
    t = tables(n, b)
    vecs = [np.array(v) for v in itertools.product((0, 1), repeat=n)]
    found = []
    for q2 in vecs:
        for q3 in vecs:
            g1 = gains(t, np.zeros(n, int), q2, q3)[0]
            free = np.flatnonzero(g1 == 0)
            for ch in itertools.product((0, 1), repeat=len(free)):
                p = (g1 > 0).astype(int)
                p[free] = ch
                _, g2, g3 = gains(t, p, q2, q3)
                if best(g2, q2) and best(g3, q3):
                    found.append(''.join(map(str, p)) + '/' + ''.join(map(str, q2)) + '/'
                                 + ''.join(map(str, q3)))
    return found


def first_gain(n, b, g2, g3):
    """Closed form of g1 when the second player calls iff j >= g2 and the third iff k >= g3."""
    i = np.arange(1, n + 1)
    f2, f3 = (g2 - 1) - (i < g2), (g3 - 1) - (i < g3)
    c2, c3 = (n - 1) - f2, (n - 1) - f3
    c2lo, c3lo = np.maximum(0, i - g2), np.maximum(0, i - g3)
    mn, mx = min(g2, g3), max(g2, g3)
    ff = f2 * f3 - ((mn - 1) - (i < mn))
    cf_lo = c2lo * f3 - np.maximum(0, np.minimum(i, g3) - g2)
    cf_hi = (c2 - c2lo) * f3 - np.maximum(0, g3 - np.maximum(i + 1, g2))
    fc_lo = c3lo * f2 - np.maximum(0, np.minimum(i, g2) - g3)
    fc_hi = (c3 - c3lo) * f2 - np.maximum(0, g2 - np.maximum(i + 1, g3))
    cc = c2 * c3 - ((n - mx + 1) - (i >= mx))
    ccw = c2lo * c3lo - np.maximum(0, i - mx)
    bet = (2 * ff + (b + 2) * (cf_lo + fc_lo) - (b + 1) * (cf_hi + fc_hi)
           + (2 * b + 2) * ccw - (b + 1) * (cc - ccw))
    return bet - (3 * (i - 1) * (i - 2) - (n - 1) * (n - 2))


def caller_gain(n, b, p, g):
    """Closed form of a caller's gain, the other caller calling iff holding a card >= g."""
    j = np.arange(1, n + 1)
    pc = np.concatenate([[0], np.cumsum(p)])
    N, N_lo = pc[j - 1], pc[np.minimum(j - 1, g - 1)]
    s = ((b + 3) * (N * ((g - 1) - (j < g)) - N_lo)
         + (2 * b + 3) * (N * np.maximum(0, j - g) - (N - N_lo))
         - b * N * (n - np.maximum(j, g - 1)))
    return s - b * (n - 2) * (pc[n] - pc[j])


def threshold_scan(n, b):
    found = []
    for g2 in range(1, n + 2):
        for g3 in range(1, n + 2):
            g1 = first_gain(n, b, g2, g3)
            free = np.flatnonzero(g1 == 0)
            q2 = (np.arange(1, n + 1) >= g2).astype(int)
            q3 = (np.arange(1, n + 1) >= g3).astype(int)
            for ch in itertools.product((0, 1), repeat=len(free)):
                p = (g1 > 0).astype(int)
                p[free] = ch
                if best(caller_gain(n, b, p, g3), q2) and best(caller_gain(n, b, p, g2), q3):
                    found.append((g2, g3, ''.join(map(str, p))))
    return found


def confirm(n, b, g2, g3, pstr):
    """Direct summation over all n(n-1)(n-2) deals."""
    p = np.array([int(c) for c in pstr])
    q2, q3 = (np.arange(1, n + 1) >= g2).astype(int), (np.arange(1, n + 1) >= g3).astype(int)
    g1, g2v, g3v = gains(tables(n, b), p, q2, q3)
    return best(g1, p) and best(g2v, q2) and best(g3v, q3)


def main(NMAX=150):
    start, out = time.perf_counter(), {}
    cont = {}
    for b in (1, 2, 3, 4):
        A, B, C = thresholds(b)
        assert check_continuous(b)
        cont[b] = [f'{A:.15f}', f'{B:.15f}', f'{C:.15f}', f'{value(b):.15f}']
    bs = best_bet()
    out['continuous'] = cont
    out['best_bet'] = [f'{bs:.6f}', f'{value(bs):.9f}']
    print('continuous:', cont, out['best_bet'])
    out['exhaustive'] = {b: {n: exhaustive(n, b) for n in range(3, 9)} for b in (1, 2, 3, 4)}
    print('exhaustive n <= 8:',
          {b: [n for n, v in d.items() if v] for b, d in out['exhaustive'].items()})
    scan = {}
    for b in (1, 2, 3, 4):
        scan[b] = {}
        for n in range(9, NMAX + 1):
            f = threshold_scan(n, b)
            if f:
                assert all(confirm(n, b, *e) for e in f)
                scan[b][n] = f
        print(b, sorted(scan[b]), flush=True)
    out['scan'] = scan
    out['nmax'] = NMAX
    out['seconds'] = round(time.perf_counter() - start)
    with open('three_check.json', 'w') as fh:
        json.dump(out, fh, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    main()
