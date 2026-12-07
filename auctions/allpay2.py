#!/usr/bin/env python3
"""Checks for Part II of the paper
'Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous Benchmarks':
the pure equilibria of the all-pay auction with two bidders.
Python 3, standard library only:      python3 allpay2.py      (writes allpay2.json)
Two bidders; values i.i.d. uniform on {0,...,x}; bids in {0,...,x}; both bidders pay their bids and the
higher bid wins; a tie is broken at random ('fair') or lost by both bidders ('lost').  S = x + 1.
A bidder with value v who bids b receives U(v, b) / (2 S), where U(v, b) = v W(b) - 2 S b,
W(b) = 2 L(b) + c(b) with fair ties and W(b) = 2 L(b) with lost ties, and L(b) and c(b) count the
rival's values that bid below b and exactly b.  All arithmetic is in integers; every step stops with
an error if a check fails."""
import json
import os
import sys
import time
from itertools import product


def wins(beta, x, rule):
    """W(b), b = 0..x, against a rival who bids according to beta"""
    S = x + 1
    c = [0] * S
    for b in beta:
        c[b] += 1
    w, below = [], 0
    for b in range(S):
        w.append(2 * below + (c[b] if rule == 'fair' else 0))
        below += c[b]
    return w


def best_sets(w, x):
    """for every value v, the bids that maximise v W(b) - 2 S b"""
    S = x + 1
    out = []
    for v in range(S):
        pay = [v * w[b] - 2 * S * b for b in range(S)]
        top = max(pay)
        out.append([b for b in range(S) if pay[b] == top])
    return out


def is_best(beta, w, x):
    S = x + 1
    for v in range(S):
        own = v * w[beta[v]] - 2 * S * beta[v]
        if any(v * w[b] - 2 * S * b > own for b in range(S)):
            return False
    return True


def restricted(x):
    """the nondecreasing bidding functions with beta(0) = 0 and beta(v) <= v - 1 for v >= 1"""
    rows = [(0,)]
    for v in range(1, x + 1):
        rows = [r + (b,) for r in rows for b in range(r[-1], v)]
    return rows


def equilibria(x, rule, candidates, allowed):
    """all equilibria (beta1, beta2) with beta2 in candidates and allowed(beta1)"""
    found = []
    for b2 in candidates:
        for b1 in product(*best_sets(wins(b2, x, rule), x)):
            if allowed(b1) and is_best(b2, wins(b1, x, rule), x):
                found.append((b1, b2))
    return sorted(found)


# ------------------------------------------- the deviations used in the proofs of Theorems 9 and 10
# Bidder 1 uses T, the highest bid used by either bidder, and 2 <= T <= x - 1.  a = (a0, a1, a2) and
# b = (b0, b1, b2) count the values of bidders 1 and 2 that bid T, T-1 and T-2.  Each entry is
# (label, bidder, value, k, m, gain): the value of the bidder bids T-k and gains `gain` (in units of
# 1/(2S)) by bidding T-m instead, so that equilibrium requires gain <= 0.

def deviations_fair(x, a, b):
    S = x + 1
    out = [('F1', 1, x, 0, -1, x * b[0] - 2 * S),
           ('F2', 1, x - a[0] + 1, 0, 1, 2 * S - (x - a[0] + 1) * (b[0] + b[1]))]
    if b[1] >= 1:
        out.append(('F3', 2, x - b[0], 1, 0, (x - b[0]) * (a[0] + a[1]) - 2 * S))
    if b[0] >= 1:
        out.append(('F4', 2, x - b[0] + 1, 0, 1, 2 * S - (x - b[0] + 1) * (a[0] + a[1])))
    if b[0] == 0 and b[1] >= 1:
        out.append(('F5', 2, x - b[1] + 1, 1, 2, 2 * S - (x - b[1] + 1) * (a[1] + a[2])))
    if a[2] >= 1:
        out.append(('F6', 1, x - a[0] - a[1], 2, 1, (x - a[0] - a[1]) * (b[1] + b[2]) - 2 * S))
    return out


def deviations_lost(x, a, b):
    S = x + 1
    out = [('L1', 1, x, 0, -1, 2 * x * b[0] - 2 * S),
           ('L2', 1, x - a[0] + 1, 0, 1, 2 * S - 2 * (x - a[0] + 1) * b[1])]
    if a[1] >= 1:
        out.append(('L3', 1, x - a[0], 1, 0, 2 * (x - a[0]) * b[1] - 2 * S))
    if b[0] >= 1:
        out.append(('L4', 2, x, 0, -1, 2 * x * a[0] - 2 * S))
        out.append(('L5', 2, x - b[0] + 1, 0, 1, 2 * S - 2 * (x - b[0] + 1) * a[1]))
    elif b[1] >= 1:
        out.append(('L6', 2, x, 1, -1, 2 * x * (a[0] + a[1]) - 4 * S))
        out.append(('L7', 2, x - b[1] + 1, 1, 2, 2 * S - 2 * (x - b[1] + 1) * a[2]))
        if a[1] == 0:
            if a[2] >= 1:
                out.append(('L8', 1, x - a[0], 2, 0, 2 * (x - a[0]) * (b[1] + b[2]) - 4 * S))
            out.append(('L9', 1, x - a[0] + 1, 0, 2, 4 * S - 2 * (x - a[0] + 1) * (b[1] + b[2])))
    return out


DEVIATIONS = {'fair': deviations_fair, 'lost': deviations_lost}


def counts_at_top(beta, T):
    return tuple(sum(1 for d in beta if d == T - k) for k in range(3))


def shifted(coeffs, x0):
    """coefficients of p(x0 + t) in t, for p(x) = sum coeffs[i] x^i"""
    out = [0] * len(coeffs)
    for i, c in enumerate(coeffs):          # (x0 + t)^i = sum_j C(i, j) x0^(i-j) t^j
        binom = 1
        for j in range(i + 1):
            out[j] += c * binom * x0 ** (i - j)
            binom = binom * (i - j) // (j + 1)
    return out


def main():
    t0 = time.time()
    out = {}

    print('1. Lemmas 11 and 12 over every pair of maps from values to bids')
    XALL = 5
    out['all_xmax'] = XALL
    out['all_counts'], out['all_dominated'], out['all_symmetric'], out['all_lists'] = {}, {}, {}, {}
    for rule in ('fair', 'lost'):
        cnt, dom, sym, lists = [], [], [], []
        for x in range(0, XALL + 1):
            S = x + 1
            full = equilibria(x, rule, list(product(range(S), repeat=S)), lambda f: True)
            for pair in full:
                for f in pair:
                    assert f[0] == 0 and all(f[v] <= f[v + 1] for v in range(x)), (rule, x, pair)
                    assert all(f[v] <= v for v in range(S)), (rule, x, pair)
            nd = sum(1 for pair in full if any(f[v] == v for f in pair for v in range(1, S)))
            if rule == 'fair' or x >= 4:
                assert nd == 0, (rule, x)
            R = set(restricted(x))
            assert sorted(p for p in full if p[0] in R and p[1] in R) == \
                equilibria(x, rule, sorted(R), lambda f: f in R), (rule, x)
            cnt.append(len(full))
            dom.append(nd)
            sym.append(sum(1 for f, g in full if f == g))
            lists.append([[list(f), list(g)] for f, g in full])
        out['all_counts'][rule], out['all_dominated'][rule], out['all_symmetric'][rule] = cnt, dom, sym
        out['all_lists'][rule] = lists
        print(f'   ties {rule}: equilibria for x = 0..{XALL}: {cnt}; '
              f'with a bid equal to the value: {dom}')
    assert out['all_dominated']['lost'][1] >= 1   # Lemma 12 fails for x = 1

    print('2. All equilibria in nondecreasing functions with beta(0) = 0 and beta(v) <= v - 1')
    XMON = 12
    counts, sym, eight, mon_lists = {}, {}, {}, {}
    for rule in ('fair', 'lost'):
        counts[rule], sym[rule], mon_lists[rule] = [], [], []
        for x in range(0, XMON + 1):
            R = restricted(x)
            Rs = set(R)
            eq = equilibria(x, rule, R, lambda f: f in Rs)
            counts[rule].append(len(eq))
            sym[rule].append(sum(1 for f, g in eq if f == g))
            if x <= 8:
                mon_lists[rule].append([[list(f), list(g)] for f, g in eq])
            if x == 8:
                eight[rule] = [[list(f), list(g)] for f, g in eq]
        exist = [x for x in range(XMON + 1) if counts[rule][x]]
        assert exist == [0, 1, 2, 3, 4, 5, 8], (rule, exist)
        print(f'   ties {rule}: equilibria for x = 0..{XMON}: {counts[rule]}; '
              f'symmetric: {sym[rule]}', flush=True)
    for rule in ('fair', 'lost'):
        assert counts[rule][:XALL + 1] == [n - d for n, d in zip(out['all_counts'][rule],
                                                                out['all_dominated'][rule])]
    out['mon_xmax'], out['counts'], out['symmetric'], out['eight'] = XMON, counts, sym, eight
    out['mon_lists'] = mon_lists
    out['strategies'] = [len(restricted(x)) for x in range(XMON + 1)]

    print('3. The deviations of the proofs of Theorems 9 and 10')
    XF = 7
    checked = {'fair': 0, 'lost': 0}
    for x in range(3, XF + 1):
        S = x + 1
        R = restricted(x)
        for rule in ('fair', 'lost'):
            W = {f: wins(f, x, rule) for f in R}
            for f1 in R:
                T = max(f1)
                if T < 2:
                    continue
                for f2 in R:
                    if max(f2) > T:
                        continue
                    a, b = counts_at_top(f1, T), counts_at_top(f2, T)
                    for label, who, v, k, m, gain in DEVIATIONS[rule](x, a, b):
                        own, w = (f1, W[f2]) if who == 1 else (f2, W[f1])
                        assert own[v] == T - k, (rule, label, f1, f2)
                        actual = (v * w[T - m] - 2 * S * (T - m)) - (v * w[T - k] - 2 * S * (T - k))
                        assert actual == gain, (rule, label, f1, f2)
                        checked[rule] += 1
    out['formula_x'], out['formula_checks'] = XF, checked
    print(f'   the gains agree with the payoffs in {checked} cases (3 <= x <= {XF})')
    XC = 16
    alive = {'fair': [], 'lost': []}
    for x in range(5, XC + 1):
        S = x + 1
        n = {'fair': 0, 'lost': 0}
        for a0 in range(1, S + 1):
            for a1 in range(0, S - a0 + 1):
                for a2 in range(0, S - a0 - a1 + 1):
                    for b0 in range(0, S + 1):
                        for b1 in range(0, S - b0 + 1):
                            for b2 in range(0, S - b0 - b1 + 1):
                                a, b = (a0, a1, a2), (b0, b1, b2)
                                for rule in ('fair', 'lost'):
                                    if all(d[5] <= 0 for d in DEVIATIONS[rule](x, a, b)):
                                        n[rule] += 1
        for rule in n:
            alive[rule].append(n[rule])
            if x >= 9:
                assert n[rule] == 0, (rule, x)
    out['case_x'], out['case_alive'] = XC, alive
    print(f'   counts at the top that pass every deviation, x = 5..{XC}: {alive}')

    print('4. Lemma 13: equilibria in which every bid is 0 or 1')
    XT = 30
    low = {'fair': [], 'lost': []}
    for rule in ('fair', 'lost'):
        for x in range(0, XT + 1):
            S = x + 1
            # the k highest values bid 1, the others 0
            prof = [tuple([0] * (S - k) + [1] * k) for k in range(0, x + 1)]
            if any(is_best(f, wins(g, x, rule), x) and is_best(g, wins(f, x, rule), x)
                   for f in prof for g in prof):
                low[rule].append(x)
    assert max(low['fair']) <= 4 and max(low['lost']) <= 2, low
    out['lemma4_xmax'], out['lemma4_low'] = XT, low
    print(f'   such equilibria exist for x in {low} and for no other x <= {XT}')

    print('5. Polynomial inequalities of the proofs: p(x) > 0 for integers x >= x0, not at x0 - 1')
    claims = [('3x > 2S', [-2, 1], 3),
              ('3(x-2) > 2S', [-8, 1], 9),
              ('2x > S', [-1, 1], 2),
              ('2(x-1) > S', [-3, 1], 4),
              ('S(x-2) > x(x-2)', [-2, 1], 3),
              ('S(x-2) > 0', [-2, -1, 1], 3),
              ('x(x-1) > S', [-1, -2, 1], 3),
              ('x(x-2) > 2S', [-2, -4, 1], 5)]
    for name, p, x0 in claims:
        q = shifted(p, x0)
        assert q[0] > 0 and all(c >= 0 for c in q), name
        assert sum(c * (x0 - 1) ** i for i, c in enumerate(p)) <= 0, name
    out['thresholds'] = len(claims)
    print(f'   {len(claims)} inequalities certified')

    out['seconds'] = round(time.time() - t0)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'allpay2.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    sys.exit(main())
