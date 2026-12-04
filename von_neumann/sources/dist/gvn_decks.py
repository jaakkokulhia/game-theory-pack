#!/usr/bin/env python3
"""Von Neumann poker on decks with repeated ranks (Theorems 4 and 5).  Python 3, standard library
only; exact arithmetic.  ms[i] = number of cards of rank i (i = 0 lowest), N = sum(ms); the deal
is without replacement (rho = 1, N(N-1) deals) or with replacement (rho = 0, N^2 deals); cards of
equal rank tie.  Payoffs are to the first player, summed over the deals.
    python3 gvn_decks.py       checks both theorems and writes data/decks.json"""
import itertools, json, random, sys, time
from fractions import Fraction as Fr
from math import gcd


# ---------- Theorem 4: the value and optimal strategies that depend on the rank only ----------
def above(ms):
    M = [0] * len(ms)
    for i in range(len(ms) - 2, -1, -1):
        M[i] = M[i + 1] + ms[i + 1]
    return M


def Delta(ms, b, C, rho):
    """Gain of betting over checking with a card of each rank against 'call with the C highest
    cards' (the rank at the margin with the fractional probability)."""
    out = []
    for m, M in zip(ms, above(ms)):
        psi = 2 * M + m
        if C <= M:
            out.append(psi - rho - (b + 2) * C)
        elif C <= M + m:
            out.append(Fr((m - rho) * (M + m - C), m) - b * M)
        else:
            out.append(b * (C - psi))
    return out


def slopes(ms, b, C, rho):
    out = []
    for m, M in zip(ms, above(ms)):
        mid = -Fr(m - rho, m)
        out.append((Fr(-(b + 2) if C <= M else (mid if C <= M + m else b)),
                    Fr(-(b + 2) if C < M else (mid if C < M + m else b))))
    return out


def U(ms, b, C, rho):
    return sum(m * max(Fr(0), d) for m, d in zip(ms, Delta(ms, b, C, rho)))


def solve(ms, b, rho):
    """min U (the value times the number of deals) and the interval of minimisers."""
    N = sum(ms)
    pts = {Fr(0), Fr(N)}
    for m, M in zip(ms, above(ms)):
        pts |= {Fr(M), Fr(M + m), Fr(2 * M + m - rho) / (b + 2), Fr(2 * M + m)}
        if m > rho:
            pts.add(M + m - Fr(b * M * m, m - rho))
    pts = sorted(p for p in pts if 0 <= p <= N)
    vals = [U(ms, b, c, rho) for c in pts]
    mn = min(vals)
    arg = [c for c, v in zip(pts, vals) if v == mn]
    return mn, arg[0], arg[-1]


def gamma(ms, C):
    gam, left = [Fr(0)] * len(ms), Fr(C)
    for i in range(len(ms) - 1, -1, -1):
        t = min(Fr(ms[i]), left)
        gam[i] = t / ms[i]
        left -= t
    return gam


def beta(ms, b, C, rho):
    d, sl, n = Delta(ms, b, C, rho), slopes(ms, b, C, rho), len(ms)
    bet = [Fr(1) if d[i] > 0 else Fr(0) for i in range(n)]
    Z = [i for i in range(n) if d[i] == 0]
    dm = sum(ms[i] * bet[i] * sl[i][0] for i in range(n))
    dp = sum(ms[i] * bet[i] * sl[i][1] for i in range(n))
    if dp < 0 and C < sum(ms):
        for i in sorted(Z, reverse=True):
            if sl[i][1] > 0 and dp < 0:
                bet[i] = min(Fr(1), -dp / (ms[i] * sl[i][1]))
                dp += bet[i] * ms[i] * sl[i][1]
    elif dm > 0 and C > 0:
        for i in sorted(Z):
            if sl[i][0] < 0 and dm > 0:
                bet[i] = min(Fr(1), dm / (ms[i] * -sl[i][0]))
                dm += bet[i] * ms[i] * sl[i][0]
    return bet


def guarantee1(ms, b, bet, rho):
    n, M = len(ms), above(ms)
    tot = sum(ms[i] * bet[i] * (2 * M[i] + ms[i] - rho) for i in range(n))
    for j in range(n):
        z = (b * sum(ms[i] * bet[i] for i in range(j + 1, n)) - (b + 2) * sum(ms[i] * bet[i] for i in range(j))
             - (ms[j] - rho) * bet[j])
        tot += ms[j] * min(Fr(0), z)
    return tot


def guarantee2(ms, b, gam, rho):
    n, M = len(ms), above(ms)
    tot = Fr(0)
    for i in range(n):
        d = (2 * M[i] + (ms[i] - rho) * (1 - gam[i]) + b * sum(ms[j] * gam[j] for j in range(i))
             - (b + 2) * sum(ms[j] * gam[j] for j in range(i + 1, n)))
        tot += ms[i] * max(Fr(0), d)
    return tot


# ---------- Theorem 5: n ranks, m suits; equilibria in pure strategies that may use the suit ----------
def is_equilibrium(n, m, b, a, k, o, rho):
    """Conditions (E1), (E2) for the numbers per rank of cards bet (a), called (k) and both (o)."""
    for j in range(n):
        E = b * sum(a[j + 1:]) - (b + 2) * sum(a[:j]) - a[j]
        if (o[j] > 0 and E + rho > 0) or (k[j] - o[j] > 0 and E > 0): return False
        if (a[j] - o[j] > 0 and E + rho < 0) or (m - a[j] - k[j] + o[j] > 0 and E < 0): return False
    for i in range(n):
        D = 2 * m * (n - 1 - i) + m - rho - k[i] + b * sum(k[:i]) - (b + 2) * sum(k[i + 1:])
        if (o[i] > 0 and D + rho < 0) or (a[i] - o[i] > 0 and D < 0): return False
        if (k[i] - o[i] > 0 and D + rho > 0) or (m - a[i] - k[i] + o[i] > 0 and D > 0): return False
    return True


def search(n, m, b, rho):
    """Exhaustive search: an equilibrium in pure strategies (a, k, o), or None."""
    for a in itertools.product(range(m + 1), repeat=n):
        opts = []
        for j in range(n):
            E = b * sum(a[j + 1:]) - (b + 2) * sum(a[:j]) - a[j]
            ins = [0] if E + rho > 0 else ([a[j]] if E + rho < 0 else list(range(a[j] + 1)))
            out = [0] if E > 0 else ([m - a[j]] if E < 0 else list(range(m - a[j] + 1)))
            opts.append([(i_ + o_, i_) for i_ in ins for o_ in out])
        for ko in itertools.product(*opts):
            k, o = [x[0] for x in ko], [x[1] for x in ko]
            if is_equilibrium(n, m, b, a, k, o, rho):
                return a, tuple(k), tuple(o)
    return None


def psi(n, m, c):
    """2 (cards of higher rank) + (cards of the same rank), for the c-th lowest card."""
    i = (c - 1) // m + 1
    return 2 * m * (n - i) + m


def solutions(n, m, b, rho):
    """All (s, p, t, C) with (b+2)p = bt and the four inequalities of Theorem 5(ii)."""
    b, N = Fr(b), n * m
    h = gcd(b.numerator, 2)
    p1, t1 = b.numerator // h, (b.numerator + 2 * b.denominator) // h
    out, s = [], 1
    while (p1 + t1) * s < N:
        p, t = p1 * s, t1 * s
        lo = max(Fr(psi(n, m, p + 1) - rho) / (b + 2), Fr(psi(n, m, N - t + 1)))
        hi = min(Fr(psi(n, m, p) - rho) / (b + 2), Fr(psi(n, m, N - t)))
        C = -(-lo.numerator // lo.denominator)
        while C <= hi:
            out.append((s, p, t, C))
            C += 1
        s += 1
    return out


def profile(n, m, p, t, C):
    """The p lowest and t highest cards bet; the C highest cards call."""
    N, a, k = n * m, [0] * n, [0] * n
    for c in list(range(1, p + 1)) + list(range(N - t + 1, N + 1)):
        a[(c - 1) // m] += 1
    for c in range(N - C + 1, N + 1):
        k[(c - 1) // m] += 1
    return a, k, [a[i] if k[i] == m else 0 for i in range(n)]


def small(n, m, b, rho):
    """Condition (i) of Theorem 5."""
    return n <= (Fr(b) + 3) / 2 + Fr(rho, 2 * m)


def has_pure(n, m, b, rho):
    return small(n, m, b, rho) or bool(solutions(n, m, b, rho))


def total(n, m, b, a, k, o, rho):
    """What the first player wins with the pure strategies (a, k, o), summed over the deals:
    the gains of his betting cards (Lemma 12)."""
    tot = Fr(0)
    for i in range(n):
        D = 2 * m * (n - 1 - i) + m - rho - k[i] + b * sum(k[:i]) - (b + 2) * sum(k[i + 1:])
        tot += o[i] * (D + rho) + (a[i] - o[i]) * D
    return tot


def period(b):
    b = Fr(b)
    return Fr(b.denominator) * (b + 1) * (b + 4) / gcd(b.numerator, 2)


if __name__ == '__main__':
    t0 = time.time()
    rng = random.Random(11)
    res = {}
    # Theorem 4 on random decks
    cnt = 0
    for _ in range(6000):
        n = rng.randint(1, 9)
        ms = [rng.randint(1, 5) for _ in range(n)] if rng.random() < .6 else [rng.choice([2, 3, 4])] * n
        if sum(ms) < 2: continue
        rho = rng.randint(0, 1)
        b = Fr(rng.choice([1, 2, 3, 5, 1, 7]), rng.choice([1, 2, 3, 4]))
        v, lo, hi = solve(ms, b, rho)
        for C in {lo, hi, (lo + hi) / 2}:
            bet, gam = beta(ms, b, C, rho), gamma(ms, C)
            assert guarantee1(ms, b, bet, rho) == v == guarantee2(ms, b, gam, rho)
            assert sum(0 < x < 1 for x in bet) <= 1 and sum(0 < x < 1 for x in gam) <= 1
        cnt += 1
    res['thm2_decks'] = cnt
    # Theorem 5: every solution of the criterion is an equilibrium
    bets = [Fr(1), Fr(2), Fr(3), Fr(4), Fr(5), Fr(6), Fr(3, 2), Fr(5, 2), Fr(7, 3), Fr(4, 3), Fr(7, 2), Fr(10),
            Fr(11, 5), Fr(5, 4), Fr(8, 3)]
    cnt = games = 0
    for rho in (0, 1):
        for m in range(1, 9):
            for b in bets:
                for n in range(1, 81):
                    if n * m < 2: continue
                    sols = solutions(n, m, b, rho)
                    if sols or small(n, m, b, rho):
                        value = solve([m] * n, b, rho)[0]          # Theorem 4
                        games += 1
                    for (s, p, t, C) in sols:
                        prof = profile(n, m, p, t, C)
                        assert is_equilibrium(n, m, b, *prof, rho)
                        closed = (sum(psi(n, m, c) - rho for c in range(1, p + 1))
                                  - b * sum(psi(n, m, c) for c in range(n * m - t + 1, n * m + 1)))
                        assert closed == total(n, m, b, *prof, rho) == value
                        cnt += 1
                    if small(n, m, b, rho):
                        assert is_equilibrium(n, m, b, [0] * n, [0] * (n - 1) + [m], [0] * n, rho) and value == 0
    res['thm3_direct'] = cnt
    res['thm3_direct_games'] = games
    res['thm3_direct_bets'] = len(bets)
    # Theorem 5: exhaustive search
    lim = {1: 13, 2: 10, 3: 8, 4: 6}
    sbets = [Fr(1), Fr(2), Fr(3), Fr(4), Fr(3, 2), Fr(5, 2)]
    games = 0
    for rho in (0, 1):
        for m in lim:
            for b in sbets:
                for n in range(1, lim[m] + 1):
                    if n * m < 2: continue
                    assert (search(n, m, b, rho) is not None) == has_pure(n, m, b, rho), (rho, m, b, n)
                    games += 1
    res['thm3_exhaustive'] = games
    res['thm3_limits'] = lim
    res['thm3_exhaustive_bets'] = [str(b) for b in sbets]
    # a bet below 1: an equilibrium outside the criterion
    res['small_bet_example'] = dict(n=3, m=3, b='1/3', found=search(3, 3, Fr(1, 3), 1) is not None,
                                    criterion=has_pure(3, 3, Fr(1, 3), 1))
    # tables: beyond the small decks of (i), the deck sizes with an equilibrium in pure strategies
    # depend only on the remainder of n modulo L (whole bets)
    table = {}
    for rho in (1, 0):
        for b in (1, 2, 3, 4):
            L = int(period(b))
            for m in (1, 2, 3, 4):
                rem = sorted({n % L for n in range(3 * L, 4 * L) if has_pure(n, m, Fr(b), rho)})
                for n in range(1, 6 * L):
                    if n * m >= 2 and not small(n, m, Fr(b), rho):
                        assert has_pure(n, m, Fr(b), rho) == has_pure(n + L, m, Fr(b), rho) == (n % L in rem)
                table[f'{rho},{b},{m}'] = dict(L=L, remainders=rem)
    res['table'] = table
    # the same for other rational bets b = u/v, with the period vL, and for more suits
    cnt = 0
    for rho in (0, 1):
        for b in bets:
            P = period(b) * b.denominator
            assert P.denominator == 1
            for m in (1, 2, 3, 4, 6, 9):
                for n in range(1, 2 * int(P) + 1):
                    if n * m >= 2 and not small(n, m, b, rho):
                        assert has_pure(n, m, b, rho) == has_pure(n + int(P), m, b, rho)
                        cnt += 1
    res['periodicity'] = cnt
    # standard decks without replacement: bets 1 <= b <= 12 with denominator at most 6
    allb = sorted({Fr(u, v) for v in range(1, 7) for u in range(v, 12 * v + 1)})
    decks = {}
    for n, m in [(13, 4), (8, 4), (9, 4), (10, 4), (12, 4), (6, 4)]:
        rows = []
        for b in allb:
            sol = solutions(n, m, b, 1)
            if sol:
                s, p, t, C = sol[0]
                assert is_equilibrium(n, m, b, *profile(n, m, p, t, C), 1)
                tot = sum(psi(n, m, c) - 1 for c in range(1, p + 1)) - b * sum(psi(n, m, c) for c in range(n * m - t + 1, n * m + 1))
                assert tot == solve([m] * n, b, 1)[0]
                rows.append(dict(b=str(b), p=p, t=t, C=C, total=str(tot), value=str(tot / (n * m * (n * m - 1)))))
        decks[f'{n}x{m}'] = rows
    res['standard'] = decks
    res['standard_bets'] = len(allb)
    res['seconds'] = round(time.time() - t0)
    json.dump(res, open('data/decks.json', 'w'), indent=1)
    print({k: v for k, v in res.items() if k not in ('table', 'standard')})
    for k, v in decks.items(): print(k, v)
