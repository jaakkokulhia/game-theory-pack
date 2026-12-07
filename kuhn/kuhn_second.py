#!/usr/bin/env python3
"""Computer-assisted steps of the proof of Theorem 12 (Kuhn poker with n cards, ante 1, bet 1):
what randomisation is worth to the second player. Python 3, standard library only; exact
arithmetic. Uses kuhn_verify.py, which must be in the same folder.  Run: python3 kuhn_second.py

V2(n) is the least to which the second player can hold the first without randomising, summed
over the n(n-1) deals. Theorem 12: for n = 6k + s other than 8,
    V2(n) = -2k^2 + (k, -k, 2 - k, 1 - k, 1 - k, -2k)[s],   and V2(8) = -2.
A reduced strategy (C, mu, delta) calls with her C highest cards and, after a check, bets with
her mu lowest and nu = 3 mu + delta highest cards (Lemmas 20 and 21)."""
from fractions import Fraction as Fr
from itertools import product
import kuhn_verify as K

N0 = 72                                   # Lemma 23 is applied from here on, n = 6k + s, k >= 12
RMIN = {-2: -4, -1: -1, 0: 0, 1: 0}


def V2(n):
    if n == 8:
        return -2
    k, s = divmod(n, 6)
    return -2 * k * k + (k, -k, 2 - k, 1 - k, 1 - k, -2 * k)[s]


def S(x):                                 # sum over j >= 1 of (x - 2j)^+
    j = (x - 1) // 2 if x > 2 else 0
    return j * x - j * (j + 1)


def S1(x):                                # sum over j >= 0 of (x - 2j)^+
    return max(x, 0) + S(x)


def B(n, mu, d):                          # Lemma 22(a): he always checks
    return 10 * mu * mu + (1 + 3 * d - 2 * n) * mu + max(-d, 0) * (n - 4 * mu - d)


def A(n, mu, d):                          # B + mu * Gamma
    return -2 * mu * mu - mu + max(-d, 0) * (n - 4 * mu - d)


def closed(n, C, mu, d):                  # Lemma 22(d), for nu < C < n - mu
    u, v, dm, dp = 2 * n - 2 - 3 * C, C - 4 * mu - d, max(-d, 0), max(d, 0)
    return (B(n, mu, d) + mu * max(u, 0) + (3 * mu + d) * max(v, 0) + S(u + 2 - dm)
            + S1(v - 1 - dp))


def her(n, C, T):                         # her pure strategy: calls with the C highest cards
    return [(Fr(int(d >= n - C)), Fr(int(d in T))) for d in range(n)]


def reduced(n, C, mu, d):
    return her(n, C, set(range(mu)) | set(range(n - 3 * mu - d, n)))


def most(n, C, T):                        # the most he can win against (C, T), integer arithmetic
    tau, a, out = len(T), 0, 0
    for c in range(1, n + 1):
        j, b = n - c, int(c - 1 in T)
        om = (n + C - 2 - 4 * j if j < C else n - 1 - 3 * C) - (2 * c - n - 1)
        out += max(om, 2 * a - tau + b, -2 * a)
        a += b
    return out


def best_reduced(n):
    """The least of most(n, C, T) over the reduced strategies, using convexity in C."""
    best = None
    for d in (-2, -1, 0, 1):
        for mu in range(n + 1):
            nu = 3 * mu + d
            if nu < 0 or mu + nu > n:
                continue
            T = set(range(mu)) | set(range(n - nu, n))
            lo, hi = 0, n                  # the least value of a convex sequence on [lo, hi]
            while hi - lo > 2:
                m1, m2 = lo + (hi - lo) // 3, hi - (hi - lo) // 3
                if most(n, m1, T) <= most(n, m2, T):
                    hi = m2
                else:
                    lo = m1
            v = min(most(n, C, T) for C in range(lo, hi + 1))
            best = v if best is None else min(best, v)
    return best


def step1():
    """Lemmas 20 and 21 against all pure strategies of the second player for small n."""
    for n in range(3, 8):                 # every call set and every bet set
        allv = min(most_general(n, g, t) for g in product((0, 1), repeat=n)
                   for t in product((0, 1), repeat=n))
        assert allv == best_reduced(n), n
    for n in range(8, 13):                # calls with the C highest cards, every bet set
        allv = min(most(n, C, {d for d in range(n) if t[d]}) for C in range(n + 1)
                   for t in product((0, 1), repeat=n))
        assert allv == best_reduced(n), n
    for n in range(3, 15):                # the card-by-card comparison of Lemma 21
        for t in product((0, 1), repeat=n):
            T = [d for d in range(n) if t[d]]
            tau = len(T)
            mu = -(-(tau - 1) // 4)
            T2 = list(range(mu)) + list(range(n - tau + mu, n))
            assert all(x <= y for x, y in zip(hcard(n, T2), hcard(n, T))), (n, t)
    print('1. Lemmas 20 and 21: all strategies for n <= 7, all bet sets for n <= 12, and the'
          ' card-by-card comparison for every bet set with n <= 14')


def most_general(n, g, t):
    return K.upper(n, [(Fr(g[d]), Fr(t[d])) for d in range(n)])


def hcard(n, T):                          # max(W_K, W_F) - (2c - n - 1) at every card
    Ts, tau, a, out = set(T), len(T), 0, []
    for c in range(n):
        b = int(c in Ts)
        out.append(max(2 * a - tau + b, -2 * a))
        a += b
    return out


def step2():
    """Lemma 22 against the exact payoffs of kuhn_verify.py."""
    cases = 0
    for n in range(3, 31):
        for d in (-2, -1, 0, 1):
            for mu in range(n + 1):
                nu = 3 * mu + d
                if nu < 0 or mu + nu > n:
                    continue
                T = set(range(mu)) | set(range(n - nu, n))
                tau = mu + nu
                for C in range(n + 1):
                    y = reduced(n, C, mu, d)
                    w = K.his_options(n, y)
                    assert K.upper(n, y) == most(n, C, T)
                    assert sum(max(o[1], o[2]) for o in w) == B(n, mu, d)
                    if C <= n - mu:
                        x = sum(w[c][0] if c < mu else max(w[c][1], w[c][2]) for c in range(n))
                        assert x == B(n, mu, d) + mu * (2 * n - 2 - 3 * C)
                    if C >= nu:
                        x = sum(w[c][0] if c >= n - nu else max(w[c][1], w[c][2])
                                for c in range(n))
                        assert x == B(n, mu, d) + nu * (C - tau)
                    if nu < C < n - mu:
                        assert closed(n, C, mu, d) == most(n, C, T)
                    cases += 1
    print(f'2. Lemma 22: {cases} reduced strategies with n <= 30, exactly as stated')


def step3():
    """Theorem 12 for 3 <= n < N0, by the least value over the reduced strategies."""
    for n in range(3, N0):
        assert best_reduced(n) == V2(n), n
    print(f'3. n(n-1)V2(n) for 3 <= n < {N0}, least over the reduced strategies: as stated')


def R(G, mu, d):
    dm, dp = max(-d, 0), max(d, 0)
    return min(mu * (max(3 * v - G, 0) + 3 * max(-v, 0)) + d * max(v, 0) + S(G - 3 * v + 2 - dm)
               + S1(v - 1 - dp) for v in range(-20, G + 20))


def quad(f):
    """f(k) for k = 12, 13, 14 -> the coefficients (a, b, c) of a k^2 + b k + c."""
    y0, y1, y2 = f(12), f(13), f(14)
    a = Fr(y2 - 2 * y1 + y0, 2)
    b = y1 - y0 - a * 25
    return a, b, y0 - a * 144 - b * 12


def nonneg(p):                            # a k^2 + b k + c >= 0 for every k >= 12
    a, b, c = p
    assert a == 0
    return b >= 0 and 12 * b + c >= 0


def step4():
    """Lemma 23 for n = 6k + s >= N0: every candidate bound is at least V2(n), and one equals it;
    the strategies of the theorem attain V2(n)."""
    for d in (-2, -1, 0, 1):
        assert RMIN[d] == min(d * max(v, 0) + S1(v - 1 - max(d, 0)) for v in range(-20, 40))
    for s in range(6):
        tight = False
        for d in (-2, -1, 0, 1):
            e0 = -(-(2 * s - 2 - 3 * d) // 12)
            G1 = 2 * s - 2 - 3 * d - 12 * (e0 - 1)
            assert 1 <= G1 <= 12 and R(G1, 10, d) == R(G1, 10 ** 6, d)
            cands = (lambda k: B(6 * k + s, k + e0, d),
                     lambda k: A(6 * k + s, k + e0 - 1, d) + R(G1, 10, d),
                     lambda k: A(6 * k + s, k + e0 - 2, d) + RMIN[d])
            for f in cands:
                p = quad(lambda k: f(k) - V2(6 * k + s))
                assert nonneg(p), (s, d, p)
                tight |= p == (0, 0, 0)
        assert tight, s
    for s, (c1, c0, m0, d) in enumerate([(4, 0, 0, 0), (4, 0, 0, 0), (4, 0, 0, 0), (4, 1, 0, 0),
                                         (4, 2, 0, 0), (4, 3, 1, -1)]):
        def f(k):
            n, C, mu = 6 * k + s, c1 * k + c0, k + m0
            assert 3 * mu + d < C < n - mu
            return closed(n, C, mu, d) - V2(n)
        assert quad(f) == (0, 0, 0), s
    print(f'4. Lemma 23 for every n >= {N0}: the bounds are at least V2(n), one of them equals it'
          ', and the strategies of Theorem 12 attain it')


if __name__ == '__main__':
    step1()
    step2()
    step3()
    step4()
