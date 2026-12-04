#!/usr/bin/env python3
"""The n-card deck (cards 1..n, ante 1, bet b): the first player's best strategy without
randomisation for every real bet (Theorem 15).  Python 3, standard library only.  Exact arithmetic:
rational bets as fractions, the bets sqrt(2) and (1+sqrt(5))/2 in a quadratic field.
    python3 gvn_pure.py        checks the theorem and writes data/pure.json"""
import json, sys, time
from fractions import Fraction as Fr


class Q:
    """a + b sqrt(d) with rational a, b."""
    d = 2

    def __init__(s, a=0, b=0): s.a, s.b = Fr(a), Fr(b)

    @staticmethod
    def of(x): return x if isinstance(x, Q) else Q(x)

    def __add__(s, o): o = Q.of(o); return Q(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Q(-s.a, -s.b)
    def __sub__(s, o): o = Q.of(o); return Q(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return Q.of(o) - s
    def __mul__(s, o): o = Q.of(o); return Q(s.a * o.a + Q.d * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = Q.of(o); den = o.a * o.a - Q.d * o.b * o.b
        return Q((s.a * o.a - Q.d * s.b * o.b) / den, (s.b * o.a - s.a * o.b) / den)

    def __rtruediv__(s, o): return Q.of(o) / s

    def sign(s):
        sa, sb = (s.a > 0) - (s.a < 0), (s.b > 0) - (s.b < 0)
        if sa == sb or sb == 0: return sa
        if sa == 0: return sb
        c = s.a * s.a - Q.d * s.b * s.b
        return sa if c > 0 else sb

    def __eq__(s, o): return (s - o).sign() == 0
    def __lt__(s, o): return (s - o).sign() < 0
    def __le__(s, o): return (s - o).sign() <= 0
    def __gt__(s, o): return (s - o).sign() > 0
    def __ge__(s, o): return (s - o).sign() >= 0
    def __float__(s): return float(s.a) + float(s.b) * Q.d ** 0.5


def floor(x):
    k = int(float(x) // 1)
    while k > x: k -= 1
    while k + 1 <= x: k += 1
    return k


def ceil(x):
    return -floor(-x)


def rho_sum(b, lo, hi, K):
    """sum of rho(j - K) over lo <= j <= hi, where rho(u) = 2u (u >= 0) and -b(2u+1) (u < 0)."""
    tot = 0 * b
    a, c = lo, min(hi, K - 1)                      # j < K
    if a <= c:
        cnt, sm = c - a + 1, (a + c) * (c - a + 1) // 2 - K * (c - a + 1)
        tot = tot - b * (2 * sm + cnt)
    a = max(lo, K)                                 # j >= K
    if a <= hi:
        tot = tot + 2 * ((a + hi) * (hi - a + 1) // 2 - K * (hi - a + 1))
    return tot


def guarantee(n, b, p, t):
    """What betting with the p lowest and the t highest cards guarantees (the second player's best
    reply calls with her K highest cards for some K): directly from the definition."""
    best = None
    for K in range(n + 1):
        v = -b * K * (p + t) + rho_sum(b, 0, t - 1, K) + rho_sum(b, n - p, n - 1, K)
        if best is None or v < best: best = v
    return best


def guarantee_set(n, b, S):
    """The same for an arbitrary set S of cards."""
    best = None
    for K in range(n + 1):
        v = 0 * b
        for c in S:
            u = n - c - K
            v = v + (-b * K + (2 * u if u >= 0 else -b * (2 * u + 1)))
        if best is None or v < best: best = v
    return best


def strip(n, b):
    """Theorem 15: the largest of 0 and E(p, t) over the whole p, t >= 1 with p + t <= n and
    -(b+2) <= bt - (b+2)p <= b; returns the maximum and a maximiser."""
    best, arg = 0 * b, (0, 0)
    for p in range(1, n):
        for t in range(max(1, ceil((b + 2) * (p - 1) / b)), min(n - p, floor(((b + 2) * p + b) / b)) + 1):
            sg = b * t - (b + 2) * p
            v = p * (2 * n - 1 - p) - (b + 2) * p * t - (0 * b - sg if sg < 0 else 0 * b) * (n - p - t)
            if v > best: best, arg = v, (p, t)
    return best, arg


def U(n, b, C):
    """U_n(C): the most that the first player wins against 'call with the C highest cards'."""
    s = 0 * b
    for i in range(1, n):
        x = 2 * i - (b + 2) * C
        if x > 0: s = s + x
    for j in range(n):
        x = C - 1 - 2 * j
        if x > 0: s = s + b * x
    return s


def total(n, b):
    """n(n-1)V(n), the least value of U_n over its breakpoints (Theorem 4)."""
    best = None
    for C in [0 * b, n + 0 * b] + [2 * i / (b + 2) for i in range(1, n)] + [k + 0 * b for k in range(1, n + 1, 2)]:
        v = U(n, b, C)
        if best is None or v < best: best = v
    return best


def second(n, b):
    """The second player without randomisation: the least of U_n over the whole numbers, which
    is attained at one of three explicit numbers (Theorem 13); checked here.
    Returns n(n-1)V_2(n) and a best number of calling cards."""
    vals = [U(n, b, C + 0 * b) for C in range(n + 1)]
    Cn = (b + 2) * (2 * n - 1) / ((b + 1) * (b + 4))
    cand = [C for C in (floor(Cn), ceil(Cn), floor(2 * n / (b + 2)) + 1) if 0 <= C <= n]
    best = min(cand, key=lambda C: float(vals[C]))
    assert all(vals[best] <= v for v in vals)
    return vals[best], best


def worth_bound(b):
    """Theorem 16(a): the bound on what randomisation is worth to the second player."""
    D = (b + 1) * (b + 4)
    return D / 16 + b * D / (4 * (b + 2) * (b + 2)) + Fr(1, 4)


if __name__ == '__main__':
    t0 = time.time()
    res = {}
    # rational bets: the strip formula against all two-block strategies
    bets = [Fr(1), Fr(2), Fr(3), Fr(4), Fr(5), Fr(7), Fr(1, 2), Fr(1, 3), Fr(2, 3), Fr(3, 2), Fr(5, 2), Fr(7, 3),
            Fr(1, 5), Fr(1, 10), Fr(17, 5), Fr(31, 10), Fr(141, 100), Fr(9), Fr(20), Fr(99, 70), Fr(1, 50)]
    NMAX, cnt = 60, 0
    for b in bets:
        for n in range(2, NMAX + 1):
            full = max(guarantee(n, b, p, t) for p in range(n + 1) for t in range(n + 1 - p))
            sm, arg = strip(n, b)
            assert sm == full == guarantee(n, b, *arg)
            T, (v2, C2) = total(n, b), second(n, b)
            assert sm <= T <= v2 and (n <= 2 + b / 2 or v2 - T <= worth_bound(b))
            cnt += 1
    res['rational'] = dict(bets=len(bets), nmax=NMAX, cases=cnt)
    print(res, round(time.time() - t0), flush=True)
    # all 2^n strategies of the first player
    brute = {}
    for name, b, top in (('2', Fr(2), 15), ('5/2', Fr(5, 2), 15), ('1/3', Fr(1, 3), 15)):
        for n in range(2, top + 1):
            best = max(guarantee_set(n, b, [c + 1 for c in range(n) if mask >> c & 1]) for mask in range(1 << n))
            assert best == strip(n, b)[0]
        brute[name] = top
    # irrational bets
    irr = {}
    for name, d, coef, top, top2 in (('sqrt2', 2, (0, 1), 13, 40), ('golden', 5, (Fr(1, 2), Fr(1, 2)), 13, 40)):
        Q.d = d
        b = Q(*coef)
        for n in range(2, top + 1):
            best = max(guarantee_set(n, b, [c + 1 for c in range(n) if mask >> c & 1]) for mask in range(1 << n))
            assert best == strip(n, b)[0]
        rows = []
        for n in range(2, top2 + 1):
            full = max(guarantee(n, b, p, t) for p in range(n + 1) for t in range(n + 1 - p))
            sm, arg = strip(n, b)
            assert sm == full
            T, (v2, C2) = total(n, b), second(n, b)
            assert sm <= T <= v2 and (n <= 2 + b / 2 or v2 - T <= worth_bound(b))
            rows.append(dict(n=n, total=float(T), w1=float(T - sm), w2=float(v2 - T), p=arg[0], t=arg[1], C=C2))
        brute[name] = top
        irr[name] = dict(two_block=top2, rows=rows)
        print(name, round(time.time() - t0), flush=True)
    res['all_strategies'] = brute
    res['irrational'] = irr
    # growth of what randomisation is worth to the first player (floating point)
    grow = {}
    for name, b in (('sqrt2', 2 ** 0.5), ('golden', (1 + 5 ** 0.5) / 2), ('3/2', 1.5), ('2', 2.0)):
        D = (b + 1) * (b + 4)
        out = []
        for N in (50, 200, 800, 3200):
            ws = []
            for n in range(N, 2 * N, max(1, N // 200)):
                Cn = (b + 2) * (2 * n - 1) / D
                cand = [2 * i / (b + 2) for i in range(max(1, int((Cn - 1) * (b + 2) / 2)), min(n - 1, int((Cn + 1) * (b + 2) / 2) + 1) + 1)]
                cand += [float(k) for k in range(max(1, int(Cn) - 2), int(Cn) + 3) if k % 2 == 1]
                T = min(sum(max(0.0, 2 * i - (b + 2) * C) for i in range(1, n)) +
                        b * sum(max(0.0, C - 1 - 2 * j) for j in range(n)) for C in cand)
                # the closed formula (Theorem 10; b >= 1) gives the same total
                c, fr = n - 0.5, lambda x: x - x // 1
                M = min([b * (c - t * D / (b + 2)) ** 2 + D * fr(b * t / (b + 2)) * (1 - fr(b * t / (b + 2)))
                         for t in (int((b + 2) * c / D), int((b + 2) * c / D) + 1)] +
                        [b * (c - p * D / b) ** 2 + b * D * fr(2 * p / b) * (1 - fr(2 * p / b))
                         for p in (int(b * c / D), int(b * c / D) + 1)])
                assert abs(T - (b * c * c - M) / D) < 1e-6 * n
                ws.append(T - strip(n, b)[0])
            out.append(dict(N=N, mean=sum(ws) / len(ws), max=max(ws), min=min(ws), scaled=sum(ws) / len(ws) / N ** (2 / 3)))
        grow[name] = out
        print(name, out, round(time.time() - t0), flush=True)
    res['growth'] = grow
    res['seconds'] = round(time.time() - t0)
    json.dump(res, open('data/pure.json', 'w'), indent=1)
