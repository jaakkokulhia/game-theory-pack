#!/usr/bin/env python3
"""What randomisation is worth for bets other than 1 (Theorem 27 and Conjectures 28 and 29 of the
paper; Kuhn poker with n cards and a bet of beta chips).
Run: python3 kuhn_worth_bets.py      (uses kuhn_any_bet.py and NumPy; writes kuhn_worth_bets.json)
Part 1 checks, in exact rational arithmetic, the strategies of the proof of Theorem 27. Part 2
computes V1(n) and V2(n) exactly by dynamic programming over the cards, in whole numbers (NumPy
int64), and compares them with Theorems 10 and 12 for the bet 1. Payoffs are summed over the
n(n-1) deals; with beta = p/q they are multiplied by q in part 2, so that they are whole numbers."""
import json
import time
from fractions import Fraction as F
from math import floor, ceil, gcd

import numpy as np

import kuhn_any_bet as ka

BETS = [F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(1), F(3, 2), F(2), F(5, 2), F(3), F(4), F(5), F(6)]
SPAN = 120                     # Part 1: deck sizes n3 .. n3 + SPAN - 1 for each bet
DP = {F(1): 40, F(2): 72, F(1, 2): 50, F(3): 50}    # Part 2: deck sizes 3 .. DP[b]


# ------------------------------------------------------------ Part 1: Theorem 27
def constants(b):
    """s = gcd(p, 2), A = (p + q)/s, delta and the bound C1 of Theorem 27(a)."""
    p, q = b.numerator, b.denominator
    s = gcd(p, 2)
    A = F(p + q, s)
    dH = (2 + b) * (F(1, 2) + A) / (2 + 2 * b)
    C1 = (2 + b) ** 2 / 16 + (2 + b) / 2 + b * A * A / 4 + b * A
    return s, A, dH, C1


def n3(b):
    """The least n >= n1(b) from which the four inequalities (B1)-(B4) of the proof hold."""
    s, A, dH, C1 = constants(b)
    a, g, e, h, k = ka.thresholds(b)
    n = ka.n1(b)
    while True:
        m = n - 1
        if ((1 - e) * m >= 1 + (2 - b) / (2 + 2 * b) + dH
                and (h - a) * m >= 1 + (2 + b) / 4 + b / (2 + 2 * b) + b * dH / (2 + b)
                and 2 * g * m >= 2 + b + (2 + 2 * b) * (A + dH)
                and b * (g * m - 1) / (1 + b) + b / (2 + 2 * b) >= dH + A):
            return n
        n += 1


def pure_first(n, b):
    """The pure strategy of the proof of Theorem 27(a): it bets with the lowest b_L cards, checks and
    folds with the rest up to d1, checks and folds and then checks and calls (k_M cards) between
    d1 and d2, checks and calls with d2, and checks and calls (k_H cards) and then bets (b_H cards)
    above d2, where p b_H = (2q + p) b_L."""
    lam, mu, nu, d0, d1, d2 = ka.params(n, b)
    p, q = b.numerator, b.denominator
    s, A, dH, C1 = constants(b)
    M, T = d2 - d1 - 1, n - d2
    c0 = ((2 + 2 * b) * T + b - 2 * M) / (2 + b)
    u = round(-c0)                                   # |W1| = (2 + b)|u + c0| <= (2 + b)/2
    t = round(F(-u) / (2 * A))                       # j = u + 2At, |j| <= A
    j = u + int(2 * A * t)
    bL, bH = p * t // s, (2 * q + p) * t // s
    kH = T - bH
    kM = kH + j
    assert 0 <= bL <= d1 - 1 and 0 <= bH <= T and 0 <= kM <= M, (b, n)
    x = ([(F(1), F(0), F(0))] * bL + [(F(0), F(0), F(1))] * (d1 - bL) + [(F(0), F(0), F(1))] * (M - kM)
         + [(F(0), F(1), F(0))] * kM + [(F(0), F(1), F(0))] + [(F(0), F(1), F(0))] * kH
         + [(F(1), F(0), F(0))] * bH)
    W1 = (2 + b) * kM + b * kH + b - 2 * M
    W2 = -b * j
    return x, dict(t=t, j=j, bL=bL, bH=bH, kM=kM, kH=kH, W1=W1, W2=W2)


def his_W(n, b, y):
    """W_B, W_K and W_F with each card against y (Lemma 1(a)), by running sums."""
    tg, te = sum(v[0] for v in y), sum(v[1] for v in y)
    out, gm, em = [], F(0), F(0)
    for c in range(1, n + 1):
        g, e = y[c - 1]
        gp, ep = tg - gm - g, te - em - e
        out.append(((n - 1) + b * gm - (2 + b) * gp, (2 * c - n - 1) + b * (em - ep), (2 * c - n - 1) - 2 * em))
        gm, em = gm + g, em + e
    return out


def her_zw(n, b, x):
    """z and w with each of her cards against x (Lemma 1(b)), by running sums."""
    tB, tK, tF = (sum(v[i] for v in x) for i in range(3))
    out, bm, km, fm = [], F(0), F(0), F(0)
    for d in range(1, n + 1):
        B, K, Fo = x[d - 1]
        bp, kp, fp = tB - bm - B, tK - km - K, tF - fm - Fo
        out.append((b * bp - (2 + b) * bm, b * (kp - km) - 2 * fp))
        bm, km, fm = bm + B, km + K, fm + Fo
    return out


def least(n, b, x):                      # what x guarantees, summed over the deals
    base = sum(v[0] * (n - 1) + (v[1] + v[2]) * (2 * c - n - 1) for c, v in enumerate(x, start=1))
    return base + sum(min(z, 0) + min(w, 0) for z, w in her_zw(n, b, x))


def most(n, b, y):                       # the most he can win against y, summed over the deals
    return sum(max(o) for o in his_W(n, b, y))


def losses(n, b, x, y):
    """L(x) and R(x) of Lemma 19 against the optimal strategy y."""
    W = his_W(n, b, y)
    L = sum(max(o) - sum(xc[i] * o[i] for i in range(3)) for o, xc in zip(W, x))
    R = sum(g * max(z, 0) + (1 - g) * max(-z, 0) + e * max(w, 0) + (1 - e) * max(-w, 0)
            for (g, e), (z, w) in zip(y, her_zw(n, b, x)))
    return L, R


def rounded_her(n, b):
    """y_n with the chances at d0, d1 and d2 rounded to the nearer of 0 and 1 (Theorem 27(b))."""
    return [(F(round(g)), F(round(e))) for g, e in ka.her(n, b)]


# ------------------------------------------------------------ Part 2: V1 and V2 exactly
NEG = -(10 ** 15)


def v1_scaled(n, p, q):
    """q n(n-1) V1(n): the most the first player guarantees without randomising. For totals bb, kk
    and ff of bets, calls and folds, a dynamic programme over the cards whose state is the number
    of bets and calls with the lower cards; z and w at each card follow from these numbers."""
    best = NEG
    for bb in range(n + 1):
        for kk in range(n - bb + 1):
            ff = n - bb - kk
            PB = np.broadcast_to(np.arange(bb + 1)[:, None], (bb + 1, kk + 1))
            PK = np.broadcast_to(np.arange(kk + 1)[None, :], (bb + 1, kk + 1))
            dp = np.full((bb + 1, kk + 1), NEG, dtype=np.int64)
            dp[0, 0] = 0
            for c in range(1, n + 1):
                pF = c - 1 - PB - PK
                ok = (pF >= 0) & (pF <= ff) & (dp > NEG)
                new = np.full_like(dp, NEG)
                zN = p * (bb - PB) - (2 * q + p) * PB
                wN = p * (kk - 2 * PK) - 2 * q * (ff - pF)
                base = q * (2 * c - n - 1)
                val = dp + q * (n - 1) + np.minimum(zN - p, 0) + np.minimum(wN, 0)          # bet
                val = np.where(ok & (PB < bb), val, NEG)
                new[1:, :] = np.maximum(new[1:, :], val[:-1, :])
                val = dp + base + np.minimum(zN, 0) + np.minimum(wN - p, 0)                # check, call
                val = np.where(ok & (PK < kk), val, NEG)
                new[:, 1:] = np.maximum(new[:, 1:], val[:, :-1])
                val = dp + base + np.minimum(zN, 0) + np.minimum(wN + 2 * q, 0)            # check, fold
                val = np.where(ok & (pF < ff), val, NEG)
                dp = np.maximum(new, val)
            best = max(best, int(dp[bb, kk]))
    return best


def v2_scaled(n, p, q):
    """q n(n-1) V2(n): the least to which the second player holds him without randomising. By
    Lemma 20, whose proof does not depend on the bet, she calls with her C highest cards; for each
    C and each number tau of bets after a check, a dynamic programme over the cards whose state is
    the number of her bets with the lower cards."""
    best = None
    cards = np.arange(1, n + 1)
    for C in range(n + 1):
        gp = np.minimum(C, n - cards)
        g = (cards > n - C).astype(np.int64)
        WB = q * (n - 1) + p * (C - gp - g) - (2 * q + p) * gp
        for tau in range(n + 1):
            A = np.arange(tau + 1)
            dp = np.full(tau + 1, -NEG, dtype=np.int64)
            dp[0] = 0
            for c in range(1, n + 1):
                base = q * (2 * c - n - 1)
                live = dp < -NEG
                cost = np.maximum(np.maximum(WB[c - 1], base + p * (2 * A - tau)), base - 2 * q * A)
                new = np.where(live, dp + cost, -NEG)                                     # checks
                cost = np.maximum(np.maximum(WB[c - 1], base + p * (2 * A + 1 - tau)), base - 2 * q * A)
                val = np.where(live, dp + cost, -NEG)                                     # bets
                new[1:] = np.minimum(new[1:], val[:-1])
                dp = new
            if best is None or dp[tau] < best:
                best = int(dp[tau])
    return best


def theorem10(n):                         # n(n-1) V1(n) for the bet 1
    kappa = {0: F(1, 2), 1: F(1, 9), 2: F(1, 2), 3: F(1, 3), 4: F(11, 18), 5: F(1, 3)}[n % 6]
    return floor(kappa - F(n * (n + 1), 18)) - (1 if n % 9 in (6, 7) else 0)


def theorem12(n):                         # n(n-1) V2(n) for the bet 1
    k, s = divmod(n, 6)
    return -2 if n == 8 else -2 * k * k + [k, -k, 2 - k, 1 - k, 1 - k, -2 * k][s]


if __name__ == '__main__':
    start, out = time.perf_counter(), {'part1': {}, 'part2': {}}
    print('1. Theorem 27: for n >= n3 the pure strategy of the proof loses L = 0 and R <= C1 against')
    print('   y_n, with |W1| <= (2 + b)/2 and |W2| <= bA; rounding y_n costs at most max(2, b) n')
    for b in BETS:
        s, A, dH, C1 = constants(b)
        lo, worst, worst2 = n3(b), F(0), F(0)
        for n in range(lo, lo + SPAN):
            v = ka.value(n, b)
            assert least(n, b, ka.his(n, b)) == most(n, b, ka.her(n, b)) == v, (b, n)
            x, par = pure_first(n, b)
            L, R = losses(n, b, x, ka.her(n, b))
            assert L == 0 and v - least(n, b, x) == R <= C1, (b, n)
            assert abs(par['W1']) <= (2 + b) / 2 and abs(par['W2']) <= b * A, (b, n)
            worst = max(worst, R)
            extra = most(n, b, rounded_her(n, b)) - v
            assert 0 <= extra <= max(2, b) * n, (b, n)
            worst2 = max(worst2, extra / n)
        out['part1'][str(b)] = dict(n3=lo, top=lo + SPAN - 1, C1=str(C1), worst=str(worst),
                                    worst2=str(worst2), A=str(A))
        print(f'   bet {str(b):>4}: n from {lo} to {lo + SPAN - 1}; C1 = {float(C1):.3f}, largest R = '
              f'{float(worst):.3f}; largest cost of rounding / n = {float(worst2):.3f}')
    print('2. V1 and V2 by dynamic programming')
    for b, top in DP.items():
        p, q = b.numerator, b.denominator
        rows = {}
        for n in range(3, top + 1):
            if not ka.certified(n, b):
                continue
            v = ka.value(n, b)
            w1 = F(v1_scaled(n, p, q), q)
            w2 = F(v2_scaled(n, p, q), q)
            if b == 1:
                assert w1 == theorem10(n) and w2 == theorem12(n), n
            rows[n] = (v - w1, w2 - v)
        out['part2'][str(b)] = {n: [str(r[0]), str(r[1])] for n, r in rows.items()}
        print(f'   bet {str(b):>3}: n from {min(rows)} to {max(rows)}; largest n(n-1)(V - V1) = '
              f'{float(max(r[0] for r in rows.values())):.3f}'
              + ('; agrees with Theorems 10 and 12' if b == 1 else ''))
    print('3. The bet 2: n(n-1)(V - V1) by n mod 12, and n(n-1)(V2 - V) as an affine function of n on')
    print('   each residue class mod 6')
    rows = {int(n): (F(a), F(c)) for n, (a, c) in out['part2']['2'].items()}
    per = {}
    for n, (d1, d2) in rows.items():
        assert per.setdefault(n % 12, d1) == d1, n
    lines = {}
    for r6 in range(6):
        ns = sorted(n for n in rows if n % 6 == r6)
        slope = (rows[ns[1]][1] - rows[ns[0]][1]) / (ns[1] - ns[0])
        icpt = rows[ns[0]][1] - slope * ns[0]
        assert all(rows[n][1] == slope * n + icpt for n in ns), r6
        lines[r6] = (slope, icpt)
    out['bet2'] = dict(first={r: str(per[r]) for r in sorted(per)},
                       second={r: [str(a), str(c)] for r, (a, c) in lines.items()},
                       nmin=min(rows), nmax=max(rows))
    print('   n(n-1)(V - V1) =', {r: str(per[r]) for r in sorted(per)})
    print('   n(n-1)(V2 - V) =', {r: f'{a} n + {c}' for r, (a, c) in lines.items()})
    out['seconds'] = round(time.perf_counter() - start)
    with open('kuhn_worth_bets.json', 'w') as fh:
        json.dump(out, fh, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')
