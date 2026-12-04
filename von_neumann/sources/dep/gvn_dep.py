#!/usr/bin/env python3
"""Von Neumann poker with dependent hands (Section 4): the hands of two of N players whose hands
are uniformly distributed on the simplex ('N shares'), and hands with the Farlie-Gumbel-Morgenstern
density 1 + theta (1-2x)(1-2y).  Exact arithmetic for the equilibria of Theorems 3 and 4; NumPy and
SciPy (floating point) for the equilibrium of Theorem 5 and for the linear programmes of the
discretised games.
    python3 gvn_dep.py         writes data/dep.json"""
import json, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import fsolve
from gvn_lp import lp_basic


def shares3(b):
    """Theorem 3: cut points and value for three shares and a bet b < 2 (exact)."""
    b = Fr(b)
    Q = 12 + 20 * b - b * b
    return dict(a=2 * b * (2 - b) / Q, d=b * (b + 10) / Q, kappa=(4 + 10 * b) / Q, V=b * (2 - b) ** 2 / Q)


def overlap(lo, hi, lo2, hi2):
    return max(0.0, min(hi, hi2) - max(lo, lo2))


def shares3_check(b, grid=4000):
    """The equilibrium conditions of Theorem 3 at the midpoints of a grid, from the definitions:
    given x, the other hand is uniform on [0, 1-x].  Returns the largest violation."""
    s = shares3(b)
    a, d, kap = float(s['a']), float(s['d']), float(s['kappa'])
    worst = 0.0
    for i in range(grid):
        x = (i + 0.5) / grid
        w = 1 - x
        if w <= 0: continue
        # first player: gain of betting, times (1 - x)
        gain = 2 * overlap(x, 1, 0, w) + b * overlap(d, x, 0, w) - (b + 2) * overlap(max(d, x), 1, 0, w)
        bets = x < a or x > kap
        worst = max(worst, -gain if bets else gain)
        # second player with hand x: change of his winnings when she calls, times (1 - x)
        S = [(0.0, a), (kap, 1.0)]
        z = sum(b * overlap(lo, hi, x, w) - (b + 2) * overlap(lo, hi, 0, min(x, w)) for lo, hi in S)
        calls = x > d
        worst = max(worst, z if calls else -z)
    return worst


def grid_value(n, dens, b):
    xs = (np.arange(n) + 0.5) / n
    w = np.array([[dens(x, y) for y in xs] for x in xs])
    w /= w.sum()
    v, gam, bet = lp_basic(w, np.sign(xs[:, None] - xs[None, :]), b)
    frac = int(((bet > 0.02) & (bet < 0.98)).sum() + ((gam > 0.02) & (gam < 0.98)).sum())
    return v, frac


# ---------- Farlie-Gumbel-Morgenstern hands with negative dependence (Theorem 4) ----------
# The functions below work with fractions (exact) and with floats.
def A2(x, th):
    """2 P(Y > x | X = x)."""
    return 2 * (1 - x) * (1 - th * (1 - 2 * x) * x)


def Cd(x, d, th):
    """P(Y > d | X = x)."""
    return (1 - d) * (1 - th * (1 - 2 * x) * d)


def p_low(x, d, th, b):
    """The gain of a bet with a hand x < d against 'call above d'."""
    return A2(x, th) - (b + 2) * Cd(x, d, th)


def p_up(x, d, th, b):
    """The same for a hand x > d."""
    return b * (Cd(x, d, th) - A2(x, th))


def Hc(t, y, th):
    """P(X <= t | Y = y)."""
    return t + th * (1 - 2 * y) * t * (1 - t)


def root(f, lo, hi, steps=44):
    """A bracket of a root of f between lo and hi, where f has opposite signs at lo and hi."""
    pos = f(lo) > 0
    for _ in range(steps):
        mid = (lo + hi) / 2
        v = f(mid)
        if v == 0: return mid, mid
        lo, hi = (mid, hi) if (v > 0) == pos else (lo, mid)
    return lo, hi


def best_reply(d, th, b):
    """Brackets of a0, a and kappa: against 'call above d' the first player gains by betting
    exactly with the hands between a0 and a and above kappa (a0 = 0 if the lowest hand gains)."""
    zero = d * 0
    k = root(lambda x: p_up(x, d, th, b), d, zero + 1)
    if p_low(zero, d, th, b) > 0:
        return (zero, zero), root(lambda x: p_low(x, d, th, b), zero, d), k
    # the lowest hand does not gain: betting gains, if at all, around the local maximum of the cubic
    disc = 36 - 24 * (1 + float(b + 2) * float(d) * (1 - float(d)) + 1 / float(th))
    if disc <= 0: return None, None, k
    x0 = zero + Fr((6 - disc ** 0.5) / 12).limit_denominator(2 ** 40)
    if not 0 < x0 < d or p_low(x0, d, th, b) <= 0: return None, None, k
    return root(lambda x: p_low(x, d, th, b), zero, x0), root(lambda x: p_low(x, d, th, b), x0, d), k


def zeta_bounds(d, th, b):
    """Bounds of zeta(d) = b P(X > kappa | Y = d) - (b+2) P(a0 < X < a | Y = d)."""
    a0, a, k = best_reply(d, th, b)
    above = lambda t: 1 - Hc(t, d, th)
    if a is None: return b * above(k[1]), b * above(k[0])
    return (b * above(k[1]) - (b + 2) * (Hc(a[1], d, th) - Hc(a0[0], d, th)),
            b * above(k[0]) - (b + 2) * (Hc(a[0], d, th) - Hc(a0[1], d, th)))


def integral(u, v, d, th, b, upper):
    """The integral of p_low (or p_up, if upper) from u to v."""
    IA = lambda x: 2 * x - (1 + th) * x ** 2 + 2 * th * x ** 3 - th * x ** 4
    IC = lambda x: (1 - d) * (1 - th * d) * x + th * d * (1 - d) * x ** 2
    w = (IA(v) - IA(u)), (IC(v) - IC(u))
    return b * (w[1] - w[0]) if upper else w[0] - (b + 2) * w[1]


def fgm_solve(th, b):
    """Floating point: the level d at which zeta vanishes."""
    lo, hi = 1e-6, 1 - 1e-6
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if sum(zeta_bounds(mid, th, b)) > 0 else (lo, mid)
    return lo


def fgm_certify(th, b, bits=17):
    """Exact arithmetic (th, b fractions, th < 0).  Certifies that zeta changes sign between two
    rational numbers d_lo < d_hi, so that the equilibrium of Theorem 4 has its level d there;
    returns brackets of a0, a, kappa and of the value, and whether the lowest hands bet."""
    th, b = Fr(th), Fr(b)
    d0 = fgm_solve(float(th), float(b))
    d_lo = Fr(int(d0 * 2 ** bits) - 1, 2 ** bits)
    d_hi = d_lo + Fr(3, 2 ** bits)
    assert zeta_bounds(d_lo, th, b)[0] > 0 > zeta_bounds(d_hi, th, b)[1]
    lo, hi = best_reply(d_lo, th, b), best_reply(d_hi, th, b)
    lowest = p_low(Fr(0), d_lo, th, b) > 0                # then also at every larger d
    assert lowest or p_low(Fr(0), d_hi, th, b) < 0
    a0 = (hi[0][0], lo[0][1])                             # a0 decreases, a and kappa increase with d
    a = (lo[1][0], hi[1][1])
    k = (lo[2][0], hi[2][1])
    # the value: at least what the first player guarantees with rational cut points ...
    u0, u1, u2 = sum(a0) / 2, sum(a) / 2, sum(k) / 2
    g = lambda t: t * (1 - t)
    assert u0 + u1 <= 1
    y0 = (1 - (b * (1 - u2) - (b + 2) * (u1 - u0)) / (th * (b * g(u2) + (b + 2) * (g(u1) - g(u0))))) / 2
    assert u1 < y0 < u2                                   # her best reply: call above y0
    low = integral(u0, u1, y0, th, b, False) + integral(u2, Fr(1), y0, th, b, True)
    # ... and at most what he wins against 'call above dm'
    dm = (d_lo + d_hi) / 2
    m0, m1, m2 = best_reply(dm, th, b)
    w = max(m0[1] - m0[0], m1[1] - m1[0], m2[1] - m2[0])
    M = max(4 + (b + 2) / 2, Fr(9, 2) * b)
    high = integral(m0[0], m1[1], dm, th, b, False) + integral(m2[0], Fr(1), dm, th, b, True) + 3 * M * w * w
    assert low <= high
    fl = lambda pair: [float(pair[0]), float(pair[1])]
    return dict(theta=str(th), b=str(b), d=fl((d_lo, d_hi)), a0=fl(a0), a=fl(a), kappa=fl(k), value=fl((low, high)),
                lowest_bet=bool(lowest))


def fgm_grid_check(th, b, grid=4000, levels=97, margin=0.002):
    """Floating point, from the density alone: zeta decreases along a grid of levels, and at the
    equilibrium of Theorem 4 no hand of a grid gains by changing its action.  Hands within
    `margin` of a cut point are left out.  Returns the largest gain found, divided by b + 2."""
    zs = [sum(zeta_bounds(float(d), th, b)) / 2 for d in np.linspace(0.02, 0.98, levels)]
    assert all(u > v for u, v in zip(zs, zs[1:]))
    d = fgm_solve(th, b)
    a0, a, k = (sum(t) / 2 for t in best_reply(d, th, b))
    assert a0 + a <= 1 and a < d < k and k > 0.5
    xs = (np.arange(grid) + 0.5) / grid
    S = ((xs > a0) & (xs < a)) | (xs > k)                    # the first player's betting hands
    worst = 0.0
    for t in xs[::37]:
        dens = (1 + th * (1 - 2 * xs) * (1 - 2 * t)) / grid   # the other hand, given the hand t
        if abs(t - d) > margin:                               # the second player with the hand t
            z = b * (dens * S * (xs > t)).sum() - (b + 2) * (dens * S * (xs < t)).sum()
            worst = max(worst, -z if t < d else z)
        if min(abs(t - a0), abs(t - a), abs(t - k), abs(t - d)) > margin:   # the first player
            gain = (dens * (2 * (xs > t) + b * (xs > d) * (xs < t) - (b + 2) * (xs > d) * (xs > t))).sum()
            worst = max(worst, -gain if (a0 < t < a or t > k) else gain)
    return worst / (b + 2)


# ---------- Farlie-Gumbel-Morgenstern hands with positive dependence (Theorem 5) ----------
def pos_equations(s1, s2, th, b):
    """The two equations of Theorem 5 in the variables s_i = 1 - 2 m_i (left side minus right
    side), and the constants lambda and mu."""
    R1, R2 = np.sqrt(1 + th * s1 * s1), np.sqrt(1 + th * s2 * s2)
    g1, g2 = (1 - s1 * s1) / 4, (1 - s2 * s2) / 4
    m1, m2 = (1 - s1) / 2, (1 - s2) / 2
    lam = 2 * th * (b + 1) * ((b + 2) * g1 + b * g2) / ((b + 2) / R1 + b / R2)
    mu = 2 * th * b * (g1 - (b + 2) * g2) / (b / R1 + (b + 2) / R2)
    E1 = lam * ((b + 2) * s1 / R1 + b * s2 / R2) - 2 * (b + 1) * (b * (1 - m2) - (b + 2) * m1)
    E2 = mu * (b * s1 / R1 + (b + 2) * s2 / R2) - 2 * b * ((1 - m1) - (b + 2) * (1 - m2))
    return E1, E2, lam, mu


def pos_solve(th, b):
    """Floating point: the solution of the equations with 0 < m1 < 1/2 < m2 < 1, followed from
    von Neumann's cut points at theta = 0; the constants and the value of Theorem 5."""
    D = (b + 1) * (b + 4)
    v = np.array([1 - 2 * b / D, 2 * (b + 2) / D - 1])
    for t in np.linspace(0, th, 9)[1:]:
        v = fsolve(lambda v: pos_equations(v[0], v[1], t, b)[:2], v, xtol=1e-13)
    E1, E2, lam, mu = pos_equations(v[0], v[1], th, b)
    assert 0 < v[0] < 1 and -1 < v[1] < 0 and abs(E1) + abs(E2) < 1e-10 * (b + 2) ** 2
    m1, m2 = (1 - v[0]) / 2, (1 - v[1]) / 2
    R1, R2 = np.sqrt(1 + th * v[0] ** 2), np.sqrt(1 + th * v[1] ** 2)
    V = m1 ** 2 * (1 + th * (1 - m1) ** 2 - mu / R1) + (1 - m2) ** 2 * (b + th * b * m2 ** 2 + mu / R2)
    return dict(theta=float(th), b=float(b), m1=float(m1), m2=float(m2), lam=float(lam), mu=float(mu), value=float(V),
                bet_half=float(lam / (b + 1)), call_half=float((1 - mu) / (b + 1)))


def pos_grid_check(th, b, grid=4000, margin=0.002):
    """Floating point, from the density alone: with the strategies of Theorem 5 the gains of
    both players vanish at the hands between m1 and m2 and have the right signs at the others.
    Hands within `margin` of m1 or m2 are left out.  Returns the largest violation, divided by
    b + 2, and the difference between the value of Theorem 5 and the first player's winnings."""
    r = pos_solve(th, b)
    m1, m2 = r['m1'], r['m2']
    xs = (np.arange(grid) + 0.5) / grid
    R3 = (1 + th * (1 - 2 * xs) ** 2) ** -1.5
    mid = (xs > m1) & (xs < m2)
    beta = np.where(mid, r['lam'] / (b + 1) * R3, 1.0)
    gamma = np.where(mid, (1 - r['mu'] * R3) / (b + 1), (xs > m2) * 1.0)
    assert 0 < beta[mid].min() and beta[mid].max() < 1 and 0 < gamma[mid].min() and gamma[mid].max() < 1
    h = 1 + th * (1 - 2 * xs[:, None]) * (1 - 2 * xs[None, :])            # density at (x, y)
    sg = np.sign(xs[:, None] - xs[None, :])
    bet = (1 - gamma)[None, :] + (gamma * (1 + b))[None, :] * sg         # winnings after a bet
    gain = (h * (bet - sg)).sum(1) / grid                                 # of a bet, for each x
    z = (h * beta[:, None] * ((1 + b) * sg - 1)).sum(0) / grid            # of a call, for each y
    far = (np.abs(xs - m1) > margin) & (np.abs(xs - m2) > margin)
    worst = max(np.abs(gain[mid & far]).max(), np.abs(z[mid & far]).max(), -gain[~mid & far].min(),
                -z[(xs < m1) & far].min(), z[(xs > m2) & far].max())
    winnings = (h * (beta[:, None] * bet + (1 - beta)[:, None] * sg)).sum() / grid ** 2
    return worst / (b + 2), abs(winnings - r['value']) / (b + 2)


if __name__ == '__main__':
    t0 = time.time()
    res = {}
    n = 240
    rows = []
    for b in (Fr(1, 2), Fr(1), Fr(3, 2), Fr(2), Fr(3)):
        v, frac = grid_value(n, lambda x, y: 1.0 if x + y <= 1 else 0.0, float(b))
        if b < 2:
            s = shares3(b)
            rows.append(dict(b=str(b), a=str(s['a']), d=str(s['d']), kappa=str(s['kappa']), V=str(s['V']),
                             Vfloat=float(s['V']), lp=float(v), violation=shares3_check(float(b))))
        else:
            rows.append(dict(b=str(b), V='0', Vfloat=0.0, lp=float(v)))
    res['shares3'] = dict(grid=n, rows=rows)
    # the best bet for three shares: the root of b^3 - 38 b^2 - 36 b + 24 in (0, 2)
    lo, hi = 0.0, 2.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if mid ** 3 - 38 * mid ** 2 - 36 * mid + 24 > 0: lo = mid
        else: hi = mid
    res['shares3_best'] = dict(b=lo, V=lo * (2 - lo) ** 2 / (12 + 20 * lo - lo * lo))
    res['shares4'] = [dict(b=b, lp=float(grid_value(n, lambda x, y: max(0.0, 1 - x - y), float(b))[0])) for b in (2, 4, 5, 6, 7)]
    print(res, round(time.time() - t0), flush=True)
    frows = []
    for theta in (Fr(-1), Fr(-3, 4), Fr(-1, 2), Fr(-1, 4)):
        for b in (Fr(1), Fr(2)):
            r = fgm_certify(theta, b, bits=32)
            v, frac = grid_value(n, lambda x, y: 1 + float(theta) * (1 - 2 * x) * (1 - 2 * y), float(b))
            assert r['value'][0] - 1e-4 < v < r['value'][1] + 1e-4
            r.update(lp=float(v), lp_fractional=frac)
            frows.append(r)
            print(r, flush=True)
    res['fgm'] = dict(grid=n, rows=frows)
    # further pairs: the equilibrium conditions from the density, in floating point
    pairs = [(th, b) for th in (-1.0, -0.9, -0.7, -0.5, -0.2, -0.05) for b in (0.1, 0.5, 1.0, 2.0, 5.0, 20.0)]
    worst = max(fgm_grid_check(th, b) for th, b in pairs)
    assert worst < 3 / 4000
    res['fgm_grid'] = dict(pairs=len(pairs), hands=4000, levels=97, worst=worst)
    # positive dependence (Theorem 5): the equilibrium in floating point, and the discretised game
    prows = []
    for theta in (0.25, 0.5, 0.75, 1.0):
        for b in (1.0, 2.0):
            r = pos_solve(theta, b)
            v, frac = grid_value(n, lambda x, y: 1 + theta * (1 - 2 * x) * (1 - 2 * y), b)
            assert abs(v - r['value']) < 1e-4
            r.update(lp=float(v), lp_fractional=frac)
            prows.append(r)
            print(r, flush=True)
    pairs = [(th, b) for th in (0.02, 0.2, 0.5, 0.7, 0.9, 1.0) for b in (0.1, 0.5, 1.0, 2.0, 5.0, 20.0)]
    checks = [pos_grid_check(th, b) for th, b in pairs]
    assert max(t[0] for t in checks) < 3 / 4000 and max(t[1] for t in checks) < 3 / 4000
    res['fgm_positive'] = dict(grid=n, rows=prows, pairs=len(pairs), hands=4000,
                               worst=max(t[0] for t in checks), worst_value=max(t[1] for t in checks))
    # where the lowest hands stop betting: located in floating point, then certified on either side
    crit = []
    for b in (1.0, 2.0):
        lo, hi = -1.0, -0.01
        for _ in range(40):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if p_low(0.0, fgm_solve(mid, b), mid, b) > 0 else (mid, hi)
        below, above = Fr(int(lo * 1000) - 1, 1000), Fr(int(lo * 1000) + 1, 1000)
        assert not fgm_certify(below, Fr(b), bits=30)['lowest_bet'] and fgm_certify(above, Fr(b), bits=30)['lowest_bet']
        crit.append(dict(b=b, theta=lo, checks_at=str(below), bets_at=str(above)))
    res['fgm_critical'] = crit
    res['seconds'] = round(time.time() - t0)
    json.dump(res, open('data/dep.json', 'w'), indent=1)
    print(crit, res['seconds'])
