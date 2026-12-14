"""The bet 1, even n: the coin biases with which the first player can play optimally (Theorem 3(b) of the paper):
pi, n - theta = 3 pi and d2 - 1 - sigma must be sums of d1, T and M numbers from {0, p, 1-p, 1}.
Compares with the integer programmes of biased.py for n <= 13, checks constructed strategies exactly, and writes
coins_even.json."""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from kuhn_beta import params, value_sum, p1_guarantee_sum
from periods import pi_sigma

def rep(t, N, p):
    """(a, i, j) with a + i*p + j*(1-p) = t, a, i, j >= 0 whole and a + i + j <= N, or None"""
    for i in range(N + 1):
        for j in range(N + 1 - i):
            a = t - i * p - j * (1 - p)
            if a >= 0 and a.denominator == 1 and a + i + j <= N:
                return int(a), i, j
    return None

def masses(n):
    P = params(n, 1); pi, sigma = pi_sigma(n, 1)
    return P, pi, 3 * pi, P['d2'] - 1 - sigma

def works(n, p):
    P, bL, bH, kM = masses(n)
    rL, rH, rM = rep(bL, P['d1'], p), rep(bH, P['T'], p), rep(kM, P['M'], p)
    return (rL, rH, rM) if rL and rH and rM else None

def build(n, p, reps):
    """the sorted coin strategy with the given representations"""
    P = params(n, 1); d1, d2 = P['d1'], P['d2']; (rL, rH, rM) = reps
    def vals(r): a, i, j = r; return [Fr(1)] * a + [1 - p] * j + [p] * i
    low = vals(rL) + [Fr(0)] * (d1 - sum(rL))
    mid = sorted(vals(rM) + [Fr(0)] * (P['M'] - sum(rM)))          # calls increasing towards d2
    top = vals(rH) + [Fr(0)] * (P['T'] - sum(rH))
    plan = {}
    for c in range(1, d1 + 1): B = low[c - 1]; plan[c] = (B, Fr(0), 1 - B)
    for i, c in enumerate(range(d1 + 1, d2)): K = mid[i]; plan[c] = (Fr(0), K, 1 - K)
    plan[d2] = (Fr(0), Fr(1), Fr(0))
    for i, c in enumerate(range(d2 + 1, n + 1)): B = top[i]; plan[c] = (B, 1 - B, Fr(0))
    return plan

if __name__ == '__main__':
    out = {}
    grid = [Fr(i, 240) for i in range(1, 121)]
    # 1. agreement with the integer programmes for n <= 13
    stored = json.load(open('biased_3_13_240.json'))
    agree = {}
    for n in (4, 6, 8, 10, 12):
        vs = Fr(stored[str(n)]['Vstar'])
        ip = sorted(Fr(p) for p, v in stored[str(n)]['curve'] if Fr(v) == vs and Fr(p) > 0)
        th = [p for p in grid if works(n, p)]
        agree[n] = (ip == th, [str(p) for p in th])
        assert ip == th, (n, ip, th)
    out['agree_small'] = {n: v[1] for n, v in agree.items()}
    print('agreement with integer programmes for n = 4..12 even:', out['agree_small'])
    # 2. exact check of constructed strategies
    checked = 0
    for n in range(4, 61, 2):
        V = value_sum(n, 1)
        for p in (Fr(1, 4), Fr(1, 12), Fr(1, 8), Fr(1, 6), Fr(5, 12), Fr(3, 8), Fr(1, 3)):
            r = works(n, p)
            if r:
                assert p1_guarantee_sum(n, 1, build(n, p, r)) == V, (n, p); checked += 1
    out['constructed_checked'] = checked
    print('constructed coin strategies checked exactly:', checked)
    # 3. which simple biases work, n even up to 200
    NMAX = 200
    simple = [Fr(1, 4), Fr(1, 12), Fr(1, 6), Fr(1, 3), Fr(5, 12), Fr(1, 8), Fr(3, 8)]
    table = {}
    for p in simple:
        ok = [n for n in range(4, NMAX + 1, 2) if works(n, p)]
        bad = [n for n in range(4, NMAX + 1, 2) if not works(n, p)]
        table[str(p)] = dict(fails=bad[:40], n_fail=len(bad), last_fail=max(bad) if bad else None)
        print(p, 'fails for', len(bad), 'even n <= %d, last' % NMAX, max(bad) if bad else None, bad[:12])
    out['simple'] = table
    # 1/4 works for every n = 0, 4, 8 (mod 18); 1/12 from some n on
    q4 = all(works(n, Fr(1, 4)) for n in range(4, NMAX + 1, 2) if n % 18 in (0, 4, 8))
    out['quarter_all_048'] = q4
    good12 = [n for n in range(4, NMAX + 1, 2) if works(n, Fr(1, 12))]
    fail12 = [n for n in range(4, NMAX + 1, 2) if not works(n, Fr(1, 12))]
    out['twelfth_from'] = (max(fail12) + 2) if fail12 else 4
    out['twelfth_fails'] = fail12
    # number of grid biases in (0,1/2] that work, by n
    out['count_grid'] = {n: sum(1 for p in grid if works(n, p)) for n in range(4, 61, 2)}
    print('1/4 for all r in {0,4,8}:', q4, '; 1/12 works for every even n >=', out['twelfth_from'], 'fails at', fail12)
    print('grid counts:', out['count_grid'])
    json.dump(out, open('coins_even.json', 'w'), indent=1)

def all_biases(n):
    """every bias p in (0,1) that works for even n: p is fixed by the low group, pi = a + i p + j (1-p)"""
    P, bL, bH, kM = masses(n); d1 = P['d1']; cands = set()
    for i in range(d1 + 1):
        for j in range(d1 + 1 - i):
            if i == j: continue
            for a in range(0, d1 + 1 - i - j):
                p = (bL - a - j) / (i - j)
                if 0 < p < 1: cands.add(p)
    return sorted(p for p in cands if works(n, p))

if __name__ == '__main__':
    out = json.load(open('coins_even.json'))
    exact = {n: [str(p) for p in all_biases(n)] for n in range(4, 41, 2)}
    out['exact_biases'] = exact
    out['none_at_all'] = [n for n, ps in exact.items() if not ps]
    print('no bias at all for even n in', out['none_at_all'])
    for n in (4, 8, 14, 16, 18): print(n, exact[n])
    json.dump(out, open('coins_even.json', 'w'), indent=1)
