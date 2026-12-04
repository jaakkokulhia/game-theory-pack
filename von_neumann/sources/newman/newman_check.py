#!/usr/bin/env python3
"""Newman's poker with n cards and the bets 1..b (ante 1): checks of Theorems 2, 3 and 5 in exact
arithmetic. Python 3, standard library only.
    Run: python3 newman_check.py   (writes newman_check.json)
A card of the first player is described by k, the number of cards above it."""
import json
import math
import time
from fractions import Fraction as F


def W(m, n, b):
    """Theorem 1: the first player's best total against the thresholds m/(s+2)."""
    tot = F(0)
    for k in range(n):
        y, s = m / (2 * k + 1), 1
        while s < b and (s + 2) * (s + 3) < 2 * y:      # the best bet for this card
            s += 1
        tot += max(0, 2 * k - m, s * m / (s + 2) - s * (2 * k + 1))
    return tot


def value(n, b):
    """n(n-1)V(n, b) = min W: W is convex and piecewise linear; bisect over its breaks."""
    P = {F(0), F(3 * n)}
    for k in range(n):
        P |= {F(2 * k), F(6 * k + 3)} | {F((2 * k + 1) * (s + 2) * (s + 3), 2) for s in range(1, b)}
    P = sorted(p for p in P if p <= 3 * n)
    lo, hi = 0, len(P) - 1
    while hi - lo > 2:
        a = (lo + hi) // 2
        lo, hi = (lo, a + 1) if W(P[a], n, b) <= W(P[a + 1], n, b) else (a, hi)
    return min(W(P[i], n, b) for i in range(lo, hi + 1))


def b_eff(n):                                  # bets above this never matter: (b+1)(b+2) >= 6n
    b = 1
    while (b + 1) * (b + 2) < 6 * n:
        b += 1
    return b


def u_of(b):                                   # Theorem 2: 1/u_b and V_b = 1 - u_b
    return 1 / (F(10, 9) + 4 * sum(F(1, ((s + 2) * (s + 3)) ** 2) for s in range(1, b)))


def continuous(b):
    """Theorem 2: the equilibrium of the continuous game with the bets 1..b, checked directly."""
    u = u_of(b)
    a, c = 1 - u, 1 - u / 3
    t = {s: 1 - 2 * u / (s + 2) for s in range(1, b + 1)}
    v = {s: 1 - 2 * u / ((s + 2) * (s + 3)) for s in range(b)}
    v[b] = F(1)
    w = {s: v[s] - v[s - 1] for s in range(1, b + 1)}
    beta = {s: s * w[s] / (s + 2) for s in range(1, b + 1)}
    assert sum(beta.values()) == a                            # the bluffs fill [0, a]
    assert all(a < t[s] <= v[s - 1] for s in range(1, b + 1))  # thresholds in the right order
    val = a * (2 * a - 1) + (c * c - c) - (a * a - a)
    val += sum((1 + s) * ((v[s] ** 2 - v[s]) - (v[s - 1] ** 2 - v[s - 1])) - s * t[s] * w[s]
               for s in range(1, b + 1))
    assert val == a
    return dict(a=a, c=c, t=t, v=v, w=w, beta=beta)


def any_bet(lo, hi=None):
    """Value of the continuous game in which every real bet from lo to hi chips is allowed
    (hi=None: no upper limit), from the formula of Spears (2026) in the units of this paper:
    (1 - q)/(7 - q) with q = (lo/(lo + 2))^3 + (2/(hi + 2))^3."""
    q = F(lo, lo + 2) ** 3 + (0 if hi is None else F(2, hi + 2) ** 3)
    return (1 - q) / (7 - q)


# ------------------------------------------------------------------ pure equilibria (Theorem 5)
def calls(m, b):                               # C(m): bet s is called with the top C_s cards
    return {s: -(-m // (s + 2)) for s in range(1, b + 1)}


def position(k, c):
    return '>' if k > c else 'h' if k == c else 'l' if k == c - 1 else '<'


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def feasible(n, C, groups):
    """Is there a best reply of the first player to C (groups: best options and positions per
    card) to which C is a best reply? The test of Lemma 8 at the second player's boundary cards."""
    bets = sorted({o for (best, pos) in groups for o in best if o})
    cnt = {s: dict.fromkeys('>hl<', 0) for s in bets}
    # groups whose bets all see them below the highest folding card ('>') and that have a choice
    # go last, the largest at the very end, where intervals replace enumeration
    def late(sg):
        return len(sg[0]) > 1 and all(p == '>' for p in sg[1] if p != '-')
    sigs = sorted(groups, key=lambda sg: (late(sg), groups[sg], sg))

    def ok(s):
        c, (X, Y, Z, V) = C[s], (cnt[s][x] for x in '>hl<')
        if c == 0:
            return X == 0
        if c == n:
            return V == 0
        return s * (Z + V) >= (s + 2) * X and s * V <= (s + 2) * (X + Y)

    def rec(i):
        if i == len(sigs):
            return all(ok(s) for s in bets)
        best, pos = sigs[i]
        N = groups[sigs[i]]
        opts = [o for o in best if o]
        if i == len(sigs) - 1 and late(sigs[i]):
            if not all(ok(s) for s in bets if s not in opts):
                return False
            lo_t = hi_t = 0                     # many interchangeable bluffs: intervals suffice
            for s in opts:
                c, (X, Y, Z, V) = C[s], (cnt[s][x] for x in '>hl<')
                lo, hi = ((0, 0 if ok(s) else -1) if c in (0, n) else
                          (max(0, -(-(s * V) // (s + 2)) - X - Y), s * (Z + V) // (s + 2) - X))
                if lo > hi:
                    return False
                lo_t, hi_t = lo_t + lo, hi_t + hi
            return lo_t <= N and (0 in best or N <= hi_t)
        for dist in compositions(N, len(best)):
            for o, p, x in zip(best, pos, dist):
                if o:
                    cnt[o][p] += x
            r = rec(i + 1)
            for o, p, x in zip(best, pos, dist):
                if o:
                    cnt[o][p] -= x
            if r:
                return True
        return False

    return rec(0)


def groups_of(n, b, C):
    G = {}
    for k in range(n):
        g = [0] + [2 * k - (s + 2) * C[s] if k >= C[s] else s * (C[s] - 1 - 2 * k)
                   for s in range(1, b + 1)]
        top = max(g)
        best = tuple(o for o in range(b + 1) if g[o] == top)
        sig = (best, tuple('-' if o == 0 else position(k, C[o]) for o in best))
        G[sig] = G.get(sig, 0) + 1
    return G


def levels(n, m):
    """For b = 1, ..., max(1, m - 2) (larger bets never matter at level m), the thresholds C(m) and
    the first player's best options at level m, built up one bet at a time; only the b at which
    level m is attained, that is (s + 2) divides m for some s <= b, are returned."""
    C, val, best, cache = {}, [0] * n, [[0] for _ in range(n)], {}
    for b in range(1, max(1, m - 2) + 1):
        C[b] = -(-m // (b + 2))
        for k in range(n):
            g = 2 * k - (b + 2) * C[b] if k >= C[b] else b * (C[b] - 1 - 2 * k)
            if g > val[k]:
                val[k], best[k] = g, [b]
            elif g == val[k]:
                best[k].append(b)
        if any(m % (s + 2) == 0 for s in range(1, b + 1)):
            G = {}
            for k in range(n):
                sig = (tuple(best[k]), tuple('-' if o == 0 else position(k, C[o]) for o in best[k]))
                G[sig] = G.get(sig, 0) + 1
            yield b, dict(C), G


# the levels left by the proof of Lemma 12 when some R_s is empty, and those below 6
LEVELS = sorted(set(range(3, 13)) | set(range(15, 31, 3)) | {36, 48, 60, 120})


def pure(n, b, ms=None):
    """The levels m (one for each distinct C(m)) with a pure equilibrium (S, C(m))."""
    out, seen = [], set()
    for m in (ms if ms is not None else range(0, 3 * n + 1)):
        C = calls(m, b)
        if tuple(C.values()) in seen:
            continue
        seen.add(tuple(C.values()))
        if feasible(n, C, groups_of(n, b, C)):
            out.append(m)
    return out


def period(b):
    """N_b of Theorem 5: the least n such that n times every block length of the continuous
    equilibrium (bluffs and value bets for each bet, thresholds) is a whole number."""
    e = continuous(b)
    nums = ([e['a'], e['c']] + list(e['t'].values()) + list(e['v'].values())
            + list(e['beta'].values()))
    return math.lcm(*[x.denominator for x in nums])


def main():
    start, out = time.perf_counter(), {}
    print('1. Theorem 2: the continuous games with the bets 1..b')
    cont = {b: continuous(b) for b in range(1, 13)}
    Vinf = (4 * math.pi ** 2 - 39) / (4 * math.pi ** 2 - 36)
    assert all(F(1) / u_of(b + 1) - F(1) / u_of(b) == F(4, ((b + 2) * (b + 3)) ** 2)
               for b in range(1, 50))
    assert abs(float(1 - u_of(4000)) - Vinf) < 1e-10
    out['Vb'] = {b: str(cont[b]['a']) for b in range(1, 9)}
    out['Vinf'] = Vinf
    print('   V_b =', out['Vb'], ' V_inf =', Vinf)
    # any real bet between the ante and b: the formula reproduces Newman's 1/7 (no limits) and
    # von Neumann's b/((b+1)(b+4)) (a single bet b); whole-number bets are worth less
    assert any_bet(0) == F(1, 7)
    assert all(any_bet(b, b) == F(b, (b + 1) * (b + 4)) for b in range(1, 13))
    iv = {b: any_bet(1, b) for b in range(1, 7)}
    assert iv[1] == cont[1]['a'] and all(cont[b]['a'] < iv[b] for b in range(2, 7))
    assert any_bet(1) == F(13, 94) and Vinf < 13 / 94
    out['any_bet'] = {b: str(v) for b, v in iv.items()}
    out['any_bet_inf'] = str(any_bet(1))
    print('   any real bet from 1 to b:', out['any_bet'], ' no upper limit:', out['any_bet_inf'])
    print('2. Theorem 3: bounds, saturation and the values with unlimited bets')
    for b in range(1, 7):
        Vb = cont[b]['a']
        for n in range(2, 121):
            T = value(n, b)
            assert n * n * Vb - (b + 1) * n <= T <= n * n * Vb + F(b * (b + 3), 8), (b, n)
    out['bounds'] = [6, 120]
    sat, table = {}, []
    for n in (10, 20, 50, 100, 200, 500, 1000):
        T = value(n, b_eff(n))
        assert value(n, b_eff(n) + 3) == T
        lo = 1
        while value(n, lo) != T:
            lo += 1
        sat[n] = lo
        table.append([n, lo, b_eff(n), float(T / (n * (n - 1)))])
    out['saturated'] = table
    print('   ', table)
    print('3. Theorem 5: pure equilibria')
    out['N'] = {b: period(b) for b in range(1, 7)}
    print('    N_b =', out['N'])
    fam = {}
    for b in (2, 3, 4, 5, 6):
        N, u = out['N'][b], u_of(b)
        m0 = 2 * u * N
        assert m0.denominator == 1
        m0 = int(m0)
        ok = [bool(pure(n, b, [m0])) for n in (N - 1, N, N + 1, N + 2)]
        assert ok == [False, True, True, False], (b, ok)
        fam[b] = [N, m0]
    out['family'] = fam
    scan = {b: [n for n in range(2, 171) if pure(n, b)] for b in (1, 2, 3)}
    assert scan[2] == [2, 41, 42, 82, 83, 123, 124, 164, 165] and scan[3] == [2]
    assert scan[1] == [2] + [n for n in range(9, 171) if n % 10 in (9, 0, 1, 2)]
    out['scan170'] = scan
    print('    all levels, n <= 170:', {b: v[:12] for b, v in scan.items()})
    # Lemma 12 when some R_s is empty: b >= 2 and a level m in LEVELS, n <= 101
    small = {}
    for n in range(2, 102):
        for m in LEVELS:
            if m > 3 * n or (m >= 6 and n > 1 + m // 2 + -(-m // 3)):   # Lemma 11(iii)
                continue
            for b, C, G in levels(n, m):
                # b = max(1, m - 2) stands for every larger bet limit as well
                if (b >= 2 or b == max(1, m - 2)) and feasible(n, C, G):
                    small.setdefault(n, set()).add((b, m))
    out['some_R_empty'] = {n: sorted(v) for n, v in small.items()}
    print('    levels of Lemma 12, n <= 101:', {n: sorted(v)[:4] for n, v in small.items()})
    out['seconds'] = round(time.perf_counter() - start)
    with open('newman_check.json', 'w') as fh:
        json.dump(out, fh, indent=1, default=str)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    main()
