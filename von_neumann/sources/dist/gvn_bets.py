#!/usr/bin/env python3
"""Von Neumann poker with several bet sizes b_1 < ... < b_k (Theorem 7): the first player checks
or chooses one of the bets, the second folds or calls.  Python 3, standard library only; exact.
    python3 gvn_bets.py        checks the theorem and writes data/bets.json"""
import json, sys, time
from fractions import Fraction as Fr
from math import lcm


# ---------- independent hands without ties (f and g on disjoint ranks) ----------
def m_values(f, g):
    """m(x) = 2 G(>x) for the ranks x that the first player can hold."""
    K, tail = len(f), 0
    out = {}
    for x in range(K - 1, -1, -1):
        if f[x] > 0:
            out[x] = 2 * tail
        tail += g[x]
    return out


def U_laws(f, g, bets, lam):
    """What the first player gains over never betting against 'call the bet b_i with the best
    hands of probability lam/(b_i + 2)'."""
    tot = Fr(0)
    for x, m in m_values(f, g).items():
        tot += f[x] * max([Fr(0), m - lam] + [b * (lam / (b + 2) - m) for b in bets])
    return tot


def kinks(ms, bets, top):
    """Candidate minimisers: the points where two of the lines that make up the maximum cross."""
    pts = {Fr(0), Fr(top)}
    for m in ms:
        lines = [(Fr(0), Fr(0)), (Fr(-1), Fr(m))] + [(Fr(b) / (b + 2), -Fr(b) * m) for b in bets]
        for i in range(len(lines)):
            for j in range(i):
                (p, q), (r, s) = lines[i], lines[j]
                if p != r:
                    pts.add((s - q) / (p - r))
    return sorted(x for x in pts if 0 <= x <= top)


def solve_laws(f, g, bets):
    pts = kinks(set(m_values(f, g).values()), bets, bets[0] + 2)
    vals = [U_laws(f, g, bets, p) for p in pts]
    return min(vals), [p for p, v in zip(pts, vals) if v == min(vals)]


def one_parameter_with_ties(f, g, bets):
    """With ties: the least, over lam, of what the first player gains over never betting against
    the strategies of the same family (used only to show that the family is then not always
    optimal).  The gain is a convex piecewise-linear function of lam; its breakpoints are among
    the crossings of the linear pieces, so the least value is exact."""
    import gvn_laws
    s, e = gvn_laws.tails(g)
    top = bets[-1] + 2

    def gain(lam):
        tot = Fr(0)
        for x in range(len(f)):
            tot += f[x] * max([Fr(0)] + [gvn_laws.Delta(g, b, min(Fr(1), lam / (b + 2)))[x] for b in bets])
        return tot
    pts = {Fr(0), Fr(top)}
    for x in range(len(f)):
        m = 2 * s[x] + e[x]
        lines = [(Fr(0), Fr(0))]
        for b in bets:
            lines += [(Fr(-1), m), (-1 / (b + 2), m - (b + 1) * s[x]), (b / (b + 2), -b * m),
                      (Fr(0), gvn_laws.Delta(g, b, Fr(1))[x])]
            pts |= {(b + 2) * s[x], (b + 2) * (s[x] + e[x]), b + 2}
        for i in range(len(lines)):
            for j in range(i):
                (p, q), (r, t) = lines[i], lines[j]
                if p != r:
                    pts.add((t - q) / (p - r))
    return min(gain(p) for p in pts if 0 <= p <= top)


# ---------- the n-card deck ----------
def W_deck(n, bets, lam):
    return sum(max([Fr(0), 2 * k - lam] + [b * (lam / (b + 2) - 1 - 2 * k) for b in bets]) for k in range(n))


def solve_deck(n, bets):
    pts = set()
    for k in range(n):
        lines = [(Fr(0), Fr(0)), (Fr(-1), Fr(2 * k))] + [(Fr(b) / (b + 2), -Fr(b) * (2 * k + 1)) for b in bets]
        for i in range(len(lines)):
            for j in range(i):
                (p, q), (r, s) = lines[i], lines[j]
                if p != r:
                    pts.add((s - q) / (p - r))
    top = (bets[0] + 2) * n
    pts = sorted({x for x in pts if 0 <= x <= top} | {Fr(0), Fr(top)})
    vals = [W_deck(n, bets, p) for p in pts]
    return min(vals), [p for p, v in zip(pts, vals) if v == min(vals)]


# ---------- the continuous game with identically distributed hands ----------
def K_of(bets):
    bs = [Fr(0)] + [Fr(b) for b in bets]
    return sum(4 * (bs[i] - bs[i - 1]) / ((bs[i] + 2) ** 2 * (bs[i - 1] + 2) ** 2) for i in range(1, len(bs)))


def continuous(bets):
    """u, the calling probabilities C_i, the value boundaries v_i (in upper-tail probability) and
    the bluffing probabilities beta_i."""
    bs = [Fr(0)] + [Fr(b) for b in bets]
    k = len(bets)
    u = 1 / (1 + K_of(bets))
    C = [2 * u / (b + 2) for b in bs[1:]]
    v = [2 * u / ((bs[i] + 2) * (bs[i - 1] + 2)) for i in range(1, k + 1)] + [Fr(0)]
    beta = [bs[i + 1] * (v[i] - v[i + 1]) / (bs[i + 1] + 2) for i in range(k)]
    assert sum(beta) == 1 - u
    return u, C, v, beta


def N_of(bets):
    """The least nu such that nu times each of u, C_i, v_i, beta_i is a whole number."""
    u, C, v, beta = continuous(bets)
    return lcm(*[x.denominator for x in [u] + C + v + beta])


def deck_profile(n, nu, bets):
    """Pure strategies for n = nu or nu + 1 cards: s1[k] = 0 (check) or i (bet b_i) for the card
    with k higher cards; calls[i] = number of highest cards that call the bet b_i."""
    u, C, v, beta = continuous(bets)
    k = len(bets)
    s1 = [0] * n
    for i in range(k):
        for kk in range(int(nu * v[i + 1]), int(nu * v[i])):
            s1[kk] = i + 1
    first_bluff = int(nu * u) + (n - nu)          # the card with nu*u higher cards bluffs iff n = nu
    kk = first_bluff
    for i in range(k):
        for _ in range(int(nu * beta[i])):
            s1[kk] = i + 1
            kk += 1
    assert kk == n
    return s1, [int(nu * c) for c in C]


def deck_is_equilibrium(n, bets, s1, calls):
    """Best replies, card by card, in exact arithmetic.  The card with k higher cards."""
    k = len(bets)
    for kk in range(n):                                    # first player
        gains = [Fr(0)]
        for i, b in enumerate(bets):
            c = calls[i]
            gains.append(2 * kk - (b + 2) * c if kk >= c else b * (c - 1 - 2 * kk))
        if gains[s1[kk]] < max(gains): return False
    for i, b in enumerate(bets):                           # second player, bet b_i
        betters = [kk for kk in range(n) if s1[kk] == i + 1]
        for j in range(n):                                 # her card has j higher cards
            z = b * sum(1 for kk in betters if kk < j) - (b + 2) * sum(1 for kk in betters if kk > j)
            if (j < calls[i] and z > 0) or (j >= calls[i] and z < 0): return False
    return True


def deck_total(n, bets, s1, calls):
    tot = Fr(0)
    for kk in range(n):
        if s1[kk]:
            b, c = bets[s1[kk] - 1], calls[s1[kk] - 1]
            tot += 2 * kk - (b + 2) * c if kk >= c else b * (c - 1 - 2 * kk)
    return tot


if __name__ == '__main__':
    t0 = time.time()
    res = {}
    sets = [[1, 2], [1, 3], [2, 4], [Fr(1, 2), 2], [1, 2, 3], [2, 6], [1, 2, 4], [Fr(1, 2), 1, 2]]
    rows = []
    for bets in sets:
        bets = [Fr(b) for b in bets]
        K = K_of(bets)
        V = K / (1 + K)
        nu = N_of(bets)
        ok = []
        for r in (1, 2):
            for n in (r * nu, r * nu + 1):
                if n > 1400: continue
                s1, calls = deck_profile(n, r * nu, bets)
                assert deck_is_equilibrium(n, bets, s1, calls), (bets, n)
                assert deck_total(n, bets, s1, calls) == V * n * (n - 1)
                if n <= 130:
                    assert solve_deck(n, bets)[0] == V * n * (n - 1)
                ok.append(n)
        rows.append(dict(bets=[str(b) for b in bets], K=str(K), V=str(V), Vfloat=float(V), N=nu, checked=ok))
        print(rows[-1], flush=True)
    res['sets'] = rows
    # the bets 1, ..., b (the companion paper on Newman's model): the number N and the value
    res['whole'] = [dict(b=b, N=N_of([Fr(i) for i in range(1, b + 1)]),
                         V=str(K_of([Fr(i) for i in range(1, b + 1)]) / (1 + K_of([Fr(i) for i in range(1, b + 1)]))))
                    for b in range(2, 7)]
    # the value increases to Newman's 1/7 as the set of bets fills the half-line
    res['dense'] = [dict(step=str(Fr(1, q)), top=T, V=float(K_of([Fr(j, q) for j in range(1, q * T + 1)]) /
                                                           (1 + K_of([Fr(j, q) for j in range(1, q * T + 1)]))))
                    for q, T in ((1, 10), (2, 20), (4, 40), (16, 80))]
    res['seconds'] = round(time.time() - t0)
    json.dump(res, open('data/bets.json', 'w'), indent=1)
    print(res['dense'], res['seconds'])
