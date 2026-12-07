#!/usr/bin/env python3
"""Kuhn poker with n cards and a bet of beta chips (ante 1): the optimal strategies x_n and y_n of
Theorem 2, the value, and the purity criteria of Theorems 4 and 5. Python 3, standard library only;
exact arithmetic.   Run: python3 kuhn_any_bet.py [NMAX]    (also writes kuhn_any_bet.json)
Cards 1..n. First player: x(c) = (bet, check-call, check-fold) with card c; second player:
y(d) = (call, bet after a check) with card d. Payoffs are his winnings summed over the n(n-1)
deals."""
import sys
from fractions import Fraction as F
from math import floor, ceil

BETS = sorted({F(i, j) for i in range(1, 13) for j in range(1, 7)}
              | {F(1, 10), F(1, 20), F(15), F(20)})


def fr(x):
    return x - floor(x)


def params(n, b):
    """lambda, mu, nu of y_n and the cards d0, d1, d2 at which she may randomise."""
    m = n - 1
    lam, mu, nu = F(2 * m) / (2 + b), b * m / ((1 + b) * (2 + b)), F(m) / (1 + b)
    return lam, mu, nu, n - floor(lam), floor(mu) + 1, n - floor(nu)


def blocks(n, lo, hi):
    """mass of each card in 'the lo lowest cards' plus 'the hi highest cards' (lo, hi real)."""
    return [max(F(0), min(F(1), lo - d)) + max(F(0), min(F(1), hi - (n - 1 - d))) for d in range(n)]


def her(n, b):
    lam, mu, nu, d0, d1, d2 = params(n, b)
    return list(zip(blocks(n, F(0), lam), blocks(n, mu, nu)))


def masses(n, b):
    """the first player's masses p (bluffs), f (folds), k (calls), t (value bets) of x_n."""
    lam, mu, nu, d0, d1, d2 = params(n, b)
    s = (2 * b * d2 - b + 2 * d1) / (2 + 2 * b)
    k = 2 * d2 - 1 - 2 * s
    t = n - s - k
    return b * t / (2 + b), s - b * t / (2 + b), k, t


def his(n, b):
    p, f, k, t = masses(n, b)
    ends = [F(0), p, p + f, p + f + k, F(n)]
    x = []
    for c in range(n):
        part = [max(F(0), min(F(c + 1), ends[i + 1]) - max(F(c), ends[i])) for i in range(4)]
        x.append((part[0] + part[3], part[2], part[1]))
    return x


def his_options(n, b, y):
    """W_B, W_K, W_F with each card (Lemma 1(a))."""
    out = []
    for c in range(1, n + 1):
        gm, gp = sum(v[0] for v in y[:c - 1]), sum(v[0] for v in y[c:])
        em, ep = sum(v[1] for v in y[:c - 1]), sum(v[1] for v in y[c:])
        out.append(((n - 1) + b * gm - (2 + b) * gp, (2 * c - n - 1) + b * (em - ep),
                    (2 * c - n - 1) - 2 * em))
    return out


def her_options(n, b, x):
    """z and w with each of her cards (Lemma 1(b))."""
    out = []
    for d in range(1, n + 1):
        bm, km, fm = (sum(v[i] for v in x[:d - 1]) for i in range(3))
        bp, kp, fp = (sum(v[i] for v in x[d:]) for i in range(3))
        out.append((b * bp - (2 + b) * bm, b * (kp - km) - 2 * fp))
    return out


def most(n, b, y):                       # the most he can win against y
    return sum(max(o) for o in his_options(n, b, y))


def least(n, b, x):                      # the least he wins with x: she replies best at every card
    base = sum(v[0] * (n - 1) + (v[1] + v[2]) * (2 * c - n + 1) for c, v in enumerate(x))
    return base + sum(min(z, 0) + min(w, 0) for z, w in her_options(n, b, x))


def value(n, b):                         # Theorem 2
    lam, mu, nu, d0, d1, d2 = params(n, b)
    return (-b * (n - 1) * (b * n + 2) / ((1 + b) * (2 + b) ** 2) + fr(mu) * (1 - fr(mu))
            + b * fr(nu) * (1 - fr(nu)))


def n0(b):
    return ceil(max(4 + b + 2 / b, 3 + F(3, 2) * b + b * b / 4))


def certified(n, b):
    """x_n and y_n are best replies to each other, and their payoff is the value of Theorem 2."""
    if min(masses(n, b)) < 0:
        return False
    return least(n, b, his(n, b)) == most(n, b, her(n, b)) == value(n, b)


def canonical(n, b):
    """Theorem 5(a): the canonical pure best replies to y_n against which y_n is a best reply,
    as tuples (b_L, a1, k_M, a2, k_H). She must be indifferent where y_n randomises and reply
    best elsewhere; it is enough to look at the cards from d1 - 1 to d1 + 1 and d2 - 1 to d2 + 1."""
    lam, mu, nu, d0, d1, d2 = params(n, b)
    phi0, psi0 = mu == floor(mu), nu == floor(nu)
    M, T = d2 - d1 - 1, n - d2

    def w(kp, km, fp):
        return b * (kp - km) - 2 * fp
    for bl in range(d1 + 1):
        bh = (2 + b) * bl / b
        if bh.denominator != 1 or bh > T:
            continue
        kh = T - int(bh)
        for a1 in 'BFK' if phi0 else 'BF':
            if not 0 <= bl - (a1 == 'B') <= d1 - 1:
                continue
            for a2 in 'KF' if psi0 else 'K':
                c1, c2, f2 = a1 == 'K', a2 == 'K', a2 == 'F'
                for km in range(M + 1):
                    fm, kt = M - km, c1 + km + c2 + kh
                    w1 = w(kt - c1, 0, fm + f2)
                    w2 = w(kh, c1 + km, 0)
                    ok = (w1 == 0 if not phi0 else w1 >= 0) and (w2 == 0 if not psi0 else w2 >= 0)
                    ok = ok and (d1 < 2 or w(kt, 0, (a1 == 'F') + fm + f2) <= 0)
                    if M >= 1:
                        ok = ok and w(kt - c1 - (fm == 0), c1, fm - (fm >= 1) + f2) >= 0
                        ok = ok and w(c2 + kh, c1 + km - (km >= 1), f2) >= 0
                    ok = ok and (T < 1 or w(max(kh - 1, 0), c1 + km + c2, 0) <= 0)
                    if ok:
                        yield bl, a1, km, a2, kh


def his_pure(n, b):                      # Theorem 5(a)
    return any(True for _ in canonical(n, b))


def bounds_hold(n, b):
    """The facts used in the proof of Theorem 5(b) hold for every canonical strategy that meets
    the conditions: a1 is not 'check and call', k_M <= k_H <= k_M + 2, k_M >= 1, M - k_M >= 1
    and b_L <= d1 - 2."""
    lam, mu, nu, d0, d1, d2 = params(n, b)
    M = d2 - d1 - 1
    return all(a1 != 'K' and km <= kh <= km + 2 and km >= 1 and M - km >= 1 and bl <= d1 - 2
               for bl, a1, km, a2, kh in canonical(n, b))


def her_pure(n, b):                      # Theorem 4
    lam, mu, nu, d0, d1, d2 = params(n, b)
    return mu.denominator == 1 and nu.denominator == 1


def den(x):
    return F(x).denominator


def lcm(*xs):
    from math import gcd
    out = 1
    for x in xs:
        out = out * x // gcd(out, x)
    return out


def thresholds(b):
    """a, g, e, h, k of the continuous game (Ferguson, Ferguson and Gawargy)."""
    D = (1 + b) * (2 + b)
    return 2 * b / ((2 + b) * D), b / (2 + b), b * (3 + b) / D, b / D, b / (1 + b)


def periods(b):                          # D2 and L for a rational bet
    a, g, e, h, k = thresholds(b)
    return lcm(den(h), den(1 - k)), lcm(*(den(x) for x in (a, g, e, h, k)))


def n1(b):
    D = (1 + b) * (2 + b)
    return max(n0(b), ceil(D * (2 + b) / (b * b) + (b + 4) / 2))


def n2(b):
    return max(n0(b), ceil(1 + (4 + 5 * b) * (2 + b) / (2 * b)),
               ceil(1 + (3 + 2 * b) * (2 + b) / b ** 2), ceil(1 + 3 * (2 + b) ** 2 / 2),
               ceil(1 + (4 + 8 * b + 5 * b * b) * (2 + b) / (2 * b * b)))


def masses_closed(n, b):
    """Lemma 15: s - d1, d2 - 1 - s, d1 - p, t and s + k - d0 in closed form."""
    lam, mu, nu, d0, d1, d2 = params(n, b)
    D, ph, ps, ch = (1 + b) * (2 + b), fr(mu), fr(nu), fr(lam)
    return (b * (2 * b * n - 2 - 3 * b) / (2 * D) + b * (ph + ps) / (1 + b),
            (2 * b * n - 4 - 6 * b - b * b) / (2 * D) + (ph + ps) / (1 + b),
            b * b * (2 * n - b - 4) / (2 * D * (2 + b)) + (1 - ph) * (D - b) / D + b * ps / (1 + b),
            (4 * n + b * b + 4 * b) / (2 * D) - ((2 + b) * ps + ph) / (1 + b),
            (4 * b * n - 4 - 8 * b - b * b) / (2 * D) + ((2 + b) * ps + ph) / (1 + b) - ch)


if __name__ == '__main__':
    import json
    import time
    from itertools import product
    start, out = time.perf_counter(), {}
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    out['nmax'], out['bets'], out['from'] = NMAX, [str(b) for b in BETS], {}
    print('1. Theorem 2: x_n and y_n are optimal and the value is as stated')
    for b in BETS:
        top = max(NMAX, n0(b) + 40)
        bad = [n for n in range(3, top + 1) if not certified(n, b)]
        assert all(n < n0(b) for n in bad), (b, bad)
        out['from'][str(b)] = [max(bad) + 1 if bad else 3, top, n0(b)]
        print(f'   bet {str(b):>5}: for every n from {max(bad) + 1 if bad else 3} to {top}'
              f' (n0 = {n0(b)})')
    print('2. Lemma 15: the closed forms of the masses')
    for b in BETS:
        for n in range(3, 120):
            lam, mu, nu, d0, d1, d2 = params(n, b)
            p, f, k, t = masses(n, b)
            s = p + f
            assert masses_closed(n, b) == (s - d1, d2 - 1 - s, d1 - p, t, s + k - d0), (b, n)
    print(f'   as stated, for {len(BETS)} bets and 3 <= n < 120')
    print('3. Small n, below the bound n1 of Theorem 4: all her strategies without randomisation')
    print('   that call with a block of her highest cards, which loses nothing, as moving a call')
    print('   to a higher card raises W_B at no card')
    out['small'] = {}
    for b in (F(1, 2), F(1), F(2), F(3), F(4)):
        bad = []
        for n in range(3, 12):
            vstar = most(n, b, her(n, b)) if certified(n, b) else None
            if vstar is None:
                continue
            best = min(most(n, b, [(F(int(d >= n - C)), F(e[d])) for d in range(n)])
                       for C in range(n + 1) for e in product((0, 1), repeat=n))
            if (best == vstar) != her_pure(n, b):
                bad.append(n)
        out['small'][str(b)] = bad
        print(f'   bet {str(b):>3}: the criterion "mu, nu whole" fails only at n = {bad} (n < 12)')
    print('4. Theorem 5: the canonical criterion is periodic modulo L from n2 on, the bounds of'
          ' its proof hold,')
    print('   and it is met for n = 1 (mod L)')
    out['periodic'] = {}
    for b in (F(1, 2), F(2, 3), F(1), F(3, 2), F(2), F(5, 2), F(3), F(4), F(5), F(6)):
        D2, L = periods(b)
        lo = n2(b)
        vals = {n: his_pure(n, b) for n in range(lo, lo + 2 * L + 1)}
        assert all(vals[n] == vals[n + L] for n in range(lo, lo + L + 1)), b
        assert all(bounds_hold(n, b) for n in vals if vals[n]), b
        assert all(vals[n] for n in vals if n % L == 1 % L), b
        res = sorted({n % L for n in vals if vals[n]})
        out['periodic'][str(b)] = [D2, L, lo, res]
        print(f'   bet {str(b):>3}: D2 = {D2}, L = {L}, n2 = {lo}; n mod L in {res}')
    out['seconds'] = round(time.perf_counter() - start)
    with open('kuhn_any_bet.json', 'w') as fh:
        json.dump(out, fh, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')
