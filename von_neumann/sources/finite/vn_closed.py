#!/usr/bin/env python3
"""Finite von Neumann poker (ante 1, bet b > 0, cards 1..n): checks of the closed formulas of
Theorems 10, 13, 14, Corollary 11, Proposition 12 in exact arithmetic. Python 3, standard library
only; uses vn_solve.py from the same folder.  Run: python3 vn_closed.py  (writes vn_closed.json)"""
import json
import time
from fractions import Fraction as F
from math import floor, ceil, gcd
import vn_solve as S

RATIONAL = [F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(3, 2), F(5, 2), F(7, 3)]


def fr(x):
    return x - floor(x)


def dist2(x):                             # squared distance from x to the whole numbers
    f = fr(x)
    return min(f, 1 - f) ** 2


def M(n, b, both=False):
    """Theorem 10: the least of h_t and v_p (t, p whole), searched outwards from the nearest;
    with both=True, the least h_t and the least v_p separately (Proposition 12)."""
    D = (b + 1) * (b + 4)
    c = F(2 * n - 1, 2)
    least = []
    for step, weight, phase in ((D / (b + 2), D, lambda k: fr(b * k / (b + 2))),
                                (D / b, b * D, lambda k: fr(2 * k / b))):
        best = None
        k0 = floor(c / step)              # k0 * step <= c < (k0 + 1) * step
        for direction in (1, -1):
            k = k0 + 1 if direction == 1 else k0
            while best is None or b * (c - k * step) ** 2 <= best:
                f = phase(k)
                val = b * (c - k * step) ** 2 + weight * f * (1 - f)
                best = val if best is None else min(best, val)
                k += direction
        least.append(best)
    return tuple(least) if both else min(least)


def families(b):
    """Proposition 12 (b whole): the remainders r modulo L at which every h_t exceeds M_n."""
    L = (b + 1) * (b + 4) // gcd(b, 2)
    return [r for r in range(L) if (lambda h, v: v < h)(*M(r + L, F(b), both=True))]


def value(n, b):                          # n(n-1)V(n) by Theorem 10, for n > 2 + b/2
    D = (b + 1) * (b + 4)
    return (b * F(2 * n - 1, 2) ** 2 - M(n, b)) / D


def kappa(r, b):                          # Corollary 11: kappa_b(r) = (b/4 - M)/D, b whole
    L = (b + 1) * (b + 4) // gcd(b, 2)
    n = r + L * (1 + (r <= 2 + b))
    return (F(b, 4) - M(n, F(b))) / ((b + 1) * (b + 4))


def V2(n, b):                             # Theorem 13: n(n-1)V2(n), every real b and n >= 2
    D = (b + 1) * (b + 4)
    c = F(2 * n - 1, 2)
    Cn = (b + 2) * (2 * n - 1) / D
    mu2 = min(D * (C - Cn) ** 2 / 4 - dist2(c - (b + 2) * C / 2) - b * dist2(F(C, 2))
              for C in (floor(Cn), ceil(Cn)))
    C0 = floor(2 * n / (b + 2)) + 1
    return min(b * c * c / D + mu2, b * ((C0 * C0) // 4)), mu2


def V2_direct(n, b):                      # the least of U_n over the whole numbers (Theorem 8)
    return min(S.U(n, b, F(C)) for C in range(n + 1))


def onset(b):
    """Theorem 13: the least n > 2 + b/2 from which W2(n) = W2(n + L) for all larger n, b whole:
    the last n violating b floor(C0^2/4) >= b c^2/D + mu2(n), plus 1."""
    D = (b + 1) * (b + 4)
    top = ceil(F((b + 2) * (b + 1) * (b + 4), 4 * b) * 2) + 10
    last = None
    for n in range(b // 2 + 3, top):
        c = F(2 * n - 1, 2)
        C0 = floor(F(2 * n, b + 2)) + 1
        v, mu2 = V2(n, F(b))
        if b * ((C0 * C0) // 4) < b * c * c / D + mu2:
            last = n
    return (last + 1) if last else b // 2 + 3


def Lam(n, b):
    """(b/D)(c^2 - dist(c, LZ)^2), the guarantee of the best strategy with sigma = 0."""
    D = (b + 1) * (b + 4)
    L = b.denominator * (b + 1) * (b + 4) / gcd(b.numerator, 2)
    c = F(2 * n - 1, 2)
    s = floor(c / L)
    e0 = min(c - s * L, (s + 1) * L - c)
    return b * (c * c - e0 * e0) / D


def V1_brute(n, b):                       # Lemma 23: the best two-block strategy
    return max(S.guarantee(n, b, p, t) for p in range(n + 1) for t in range(n + 1 - p))


def sigma_pos_fail(n, b):
    """Lemma 26: a two-block strategy with sigma > 0 beats Lam iff (c - x_p)^2 + eta_p x_p < e0^2
    for some p; only |x_p - c| < L/2 can satisfy it, as e0 <= L/2."""
    D = (b + 1) * (b + 4)
    L = (b + 1) * (b + 4) // gcd(b, 2)
    c = F(2 * n - 1, 2)
    e0 = min(fr(c / L), 1 - fr(c / L)) * L
    for p in range(max(1, floor(b * (c - L) / D)), ceil(b * (c + L) / D) + 1):
        t = floor(F((b + 2) * p, b)) + 1
        if p + t > n:
            continue
        x, eta = F(p * D, b), F((b + 2) * (b * t - (b + 2) * p), b)
        if (c - x) ** 2 + eta * x < e0 * e0:
            return True
    return False


def n_minus(b):                           # sigma < 0 strategies cannot beat Lam from here on
    L = (b + 1) * (b + 4) // gcd(b, 2)
    return F(L * L, 4 * (b + 2)) + F(b + 4, 4)


def nstar(b):
    """Theorem 14(a): the least deck size from which n(n-1)V1 = Lam (b whole)."""
    if b <= 2:
        return 2
    if b in (3, 4):
        return 99 if b == 3 else 14
    if b % 2 == 0:
        return (b ** 3 + 4 * b * b - 4) // 4
    return (2 * (b * (b + 3) // 4) - 3) * (b + 1) * (b + 4) // 2 + 2


def nstar_classes(b):
    """1 + max(n1, n2) for odd b >= 3, from s1, s2 and w in the proof of Theorem 14(a)."""
    L = (b + 1) * (b + 4)
    s1 = ceil(F((b * b - 1) * (b + 5), 4 * (b + 2))) - 1
    s2 = ceil(F((b + 1) * (b * b + 4 * b - 1), 4 * (b + 2))) - 1
    bound = -F(b * b + 6 * b + 7, 2) - F(2 * (b + 2) * s2, b + 1)
    w = ceil(bound) - 1
    w -= (w % 2 == 0)                     # the largest odd whole number below the bound
    return max(s1 * L + L // 2, s2 * L + (w + 1) // 2) + 1


def thm9_bound(b):                        # the deck size from which Theorem 9 gives equality
    L = (b + 1) * (b + 4) // gcd(b, 2)
    x = (F(b * L * L, 2) + F((b + 2) ** 2, 2 * b)) / (b + 2)
    return ceil((x + 1) / 2)


def N_rational(b):                        # Theorem 14(b)
    u, v = b.numerator, b.denominator
    L = v * (b + 1) * (b + 4) / gcd(u, 2)
    return ceil(max(v * (L * L + (b + 2) * (b + 4)) / (4 * (b + 2)),
                    b * v * L * L / (4 * (b + 2)) + (b + 2) / (4 * b * v) + F(1, 2)))


def main():
    start, out = time.perf_counter(), {}
    whole = [F(b) for b in range(1, 9)]
    print('1. Theorem 10 and the first part of Theorem 13 against direct minimisation of U_n')
    for b in whole + RATIONAL:
        for n in range(floor(2 + b / 2) + 1, 61):
            m, lo, hi = S.value(n, b)
            assert value(n, b) == m, (b, n)
        for n in range(2, 61):
            assert V2(n, b)[0] == V2_direct(n, b), (b, n)
    print(f'   both agree for the bets 1 to 8 and {", ".join(map(str, RATIONAL))}, n <= 60')
    out['t10_bets'] = [str(b) for b in whole + RATIONAL]
    print('2. Corollary 11: kappa_b in closed form; its largest value at r != 0, 1')
    for b in range(1, 7):                 # one period against direct minimisation
        L = (b + 1) * (b + 4) // gcd(b, 2)
        for n in range(L + 3, 2 * L + 3):
            m, lo, hi = S.value(n, F(b))
            assert kappa(n % L, b) == m - F(b * n * (n - 1), (b + 1) * (b + 4)), (b, n)
    BK = 40
    for b in range(1, BK + 1):
        L = (b + 1) * (b + 4) // gcd(b, 2)
        k = [kappa(r, b) for r in range(L)]
        assert k[0] == k[1] == 0 and all(k[r] == k[(1 - r) % L] for r in range(L))
        top = max(k[2:])
        r0 = (b + 1) * (b + 3) // 2 if b % 2 else 2
        assert top == (F(-(b + 1), L) if b % 2 else F(-b, L)) and k[r0 % L] == top, b
    out['kappa_bmax'] = BK
    print(f'   as stated for every whole b <= {BK}; closed form = direct for b <= 6')
    print('3. Proposition 12: where every h_t exceeds M_n (b whole)')
    BF = 40
    for b in range(1, BF + 1):
        L = (b + 1) * (b + 4) // gcd(b, 2)
        want = [] if b % 2 == 0 else sorted(((k + 1) * (b + 3) // 2 + k * (L // 2)) % L
                                            for k in range(1, b))
        assert families(b) == want and len(want) == (b - 1) * (b % 2), b
    out['families_bmax'] = BF
    print(f'   no remainder for even b, the b - 1 remainders stated for odd b; every b <= {BF}')
    print('4. Theorem 13: where the second player\'s worth becomes periodic (b whole)')
    ons = {b: onset(b) for b in range(1, 17)}
    for b in range(1, 7):                 # against direct computation of the worth
        L = (b + 1) * (b + 4) // gcd(b, 2)
        D = (b + 1) * (b + 4)
        top = ons[b] + 2 * L
        w = {}
        for n in range(b // 2 + 3, top + L + 1):
            m, lo, hi = S.value(n, F(b))
            w[n] = V2_direct(n, F(b)) - m
        per = [n for n in range(b // 2 + 3, top + 1) if w[n] != w[n + L]]
        assert (max(per) + 1 if per else b // 2 + 3) == ons[b], b
    out['onset'] = ons
    print('   ', ons)
    print('5. Lemma 26 and Theorem 14(a): the first player\'s formula and its least deck size')
    for b in [F(x) for x in range(1, 7)] + [F(1, 2), F(3, 2)]:
        D = (b + 1) * (b + 4)
        for n in range(2, 31):
            for p in range(1, n + 1):
                tp = floor((b + 2) * p / b) + 1
                if p + tp > n:
                    continue
                sg = b * tp - (b + 2) * p
                x, eta, c = p * D / b, (b + 2) * sg / b, F(2 * n - 1, 2)
                g = S.guarantee(n, b, p, tp)
                assert g == b * x * (2 * c - x - eta) / D, (b, n, p)
                assert all(S.guarantee(n, b, p, t) <= g for t in range(tp, n - p + 1))
    ns = {}
    BN = 20
    for b in range(1, BN + 1):            # all two-block strategies for b = 1, 2, 3, 4, 6;
        top = thm9_bound(b) + 2           # Lemma 26 otherwise (b = 5: all of them below n_minus)
        last = None
        for n in range(2, top + 1):
            if b in (1, 2, 3, 4, 6) or (b == 5 and n < n_minus(b)):
                v = V1_brute(n, F(b))
                assert v >= Lam(n, F(b))
                fail = v != Lam(n, F(b))
            else:
                fail = sigma_pos_fail(n, b)
            if fail:
                last = n
        ns[b] = (last + 1) if last else 2
        assert ns[b] == nstar(b), (b, ns[b], nstar(b))
        assert b < 5 or b == 6 or nstar(b) > n_minus(b)
    BA = 2001
    for b in range(3, BA + 1, 2):         # the closed form against 1 + max(n1, n2) of the proof
        assert nstar(b) == nstar_classes(b), b
    out['nstar'] = ns
    out['nstar_closed_bmax'] = BA
    print('   ', ns)
    print(f'   closed form = 1 + max(n1, n2) for every odd b <= {BA}')
    print('6. Theorem 14(b): rational bets')
    rat = {}
    for b in (F(1, 2), F(2, 3), F(1, 3), F(3, 2)):
        N = N_rational(b)
        last = None
        for n in range(2, N + 11):
            v1 = V1_brute(n, b)
            assert v1 >= Lam(n, b), (b, n)
            if v1 != Lam(n, b):
                last = n
        assert last is None or last < N, b
        rat[str(b)] = [N, last]
    out['rational'] = rat
    print('   ', rat)
    out['seconds'] = round(time.perf_counter() - start)
    with open('vn_closed.json', 'w') as fh:
        json.dump(out, fh, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    main()
