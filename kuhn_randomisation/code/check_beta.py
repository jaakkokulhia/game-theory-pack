"""Checks, in exact arithmetic, of the results for every bet (Theorems A, B and C of the paper).

  A  second player with k outcomes: an optimal strategy exists iff k*mu and k*nu are whole (integer programmes)
  B  first player with k outcomes when phi, psi > 0: iff k*pi and k*sigma are whole (integer programmes)
  C  the k-outcome strategies of the proof of Theorem C and the rounded y_n, evaluated exactly
Writes check_beta.json. Usage: python3 check_beta.py [A] [B] [C]   (default: all)
"""
import os, sys, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from kuhn_beta import (params, n0, n1, value_sum, x_n, y_n, p1_guarantee_sum, p2_guarantee_sum,
                       p1_guarantee_tree, beh_from_plan, p2_Vk_sum, p1_feasible_k)
from periods import thresholds, D2, Lper, pi_sigma, e1, e2

BETAS = [Fr(1, 2), Fr(1), Fr(2), Fr(3), Fr(4)]

def frac_s(x): return str(x)

def A_const(beta):
    p, q = beta.numerator, beta.denominator; s = math.gcd(p, 2); return Fr(p + q, s)

def delta_const(beta):
    return (2 + beta) * (Fr(1, 2) + A_const(beta)) / (2 + 2 * beta)

def C1k(beta, k):
    A = A_const(beta)
    return ((2 + beta) / 2 + beta * A) / k + ((2 + beta) ** 2 / 16 + beta * A * A / 4) / (k * k)

def conds(n, beta):
    """The four conditions on m = n-1 of the proof of Theorem 27(a) of [K1], which define n3."""
    a, g, e, h, kt = thresholds(beta); m = n - 1; A = A_const(beta); dl = delta_const(beta); b = beta
    c1 = (1 - e) * m >= 1 + (2 - b) / (2 + 2 * b) + dl
    c2 = (h - a) * m >= 1 + (2 + b) / 4 + b / (2 + 2 * b) + b * dl / (2 + b)
    c3 = 2 * g * m >= 2 + b + (2 + 2 * b) * (A + dl)
    c4 = b * g * m / (1 + b) >= A + dl + b / (2 + 2 * b)
    return c1, c2, c3, c4

def n3(beta):
    n = math.ceil(n1(beta))
    while not all(conds(n, beta)): n += 1
    return n

def nearest(x):
    """a whole number nearest to the Fraction x"""
    f = math.floor(x)
    return f if x - f <= Fr(1, 2) else f + 1

def construct(n, beta, k):
    """The k-outcome strategy of the proof of Theorem C(a); returns (plan, W1, W2) or None if a mass is out of range."""
    P = params(n, beta); b = beta; p, q = b.numerator, b.denominator; s = math.gcd(p, 2)
    A = Fr(p + q, s); twoA = 2 * A; assert twoA.denominator == 1
    d1, d2, M, T = P['d1'], P['d2'], P['M'], P['T']
    c0 = ((2 + 2 * b) * T + b - 2 * M) / (2 + b)
    u = nearest(-k * c0)
    t = nearest(Fr(-u) / twoA); j = u + int(twoA) * t
    assert abs(j) <= A
    bL = Fr(p, s) * t / k; bH = Fr(2 * q + p, s) * t / k; kH = T - bH; kM = kH + Fr(j, k)
    if not (0 <= bL <= d1 and 0 <= kH <= T and 0 <= kM <= M):
        return None
    clip = lambda x: min(Fr(1), max(Fr(0), x))
    plan = {}
    for c in range(1, n + 1):
        if c <= d1:
            B = clip(bL - (c - 1)); plan[c] = (B, Fr(0), 1 - B)
        elif c < d2:
            K = clip(kM - (d2 - 1 - c)); plan[c] = (Fr(0), K, 1 - K)
        elif c == d2:
            plan[c] = (Fr(0), Fr(1), Fr(0))
        else:
            K = clip(kH - (c - d2 - 1)); plan[c] = (1 - K, K, Fr(0))
    W1 = (2 + b) * kM + b * kH + b - 2 * M; W2 = b * (kH - kM)
    for c, (B, K, F) in plan.items():   # behavioural probabilities on the k-grid
        sB = B; tK = K / (1 - B) if B < 1 else Fr(0)
        assert (sB * k).denominator == 1 and (tK * k).denominator == 1, (n, k, c, plan[c])
    return plan, W1, W2

def round_y(n, beta, k):
    gam, eta = y_n(n, beta)
    r = lambda x: Fr(nearest(x * k), k)
    return {d: r(v) for d, v in gam.items()}, {d: r(v) for d, v in eta.items()}

def check_A(out):
    rows = []
    for beta in [Fr(1, 2), Fr(2), Fr(3)]:
        lo = math.ceil(n1(beta)); mism = 0; cnt = 0
        for n in range(lo, lo + 14):
            P = params(n, beta); V = value_sum(n, beta)
            for k in range(1, 13):
                pred = (k * P['mu']).denominator == 1 and (k * P['nu']).denominator == 1
                v, y, st = p2_Vk_sum(n, beta, k)
                assert st == 'Optimal', st
                cnt += 1; mismatch = (v == V) != pred
                mism += mismatch
        rows.append(dict(beta=frac_s(beta), n_from=lo, n_to=lo + 13, k_max=12, cases=cnt, mismatches=mism))
        print('A', rows[-1], flush=True)
    out['A'] = rows

def check_B(out):
    plan_cases = {Fr(2): (range(7, 23), [1, 2, 3, 4, 5, 6]), Fr(1, 2): (range(9, 17), [1, 2, 3, 6]),
                  Fr(3): (range(10, 17), [1, 2, 4, 8]), Fr(4): (range(13, 21), [1, 3, 5]),
                  Fr(1): (range(8, 21, 2), [1, 2, 3, 4, 6])}
    rows = []
    for beta, (ns, ks) in plan_cases.items():
        cnt = mism = unknown = 0
        for n in ns:
            P = params(n, beta)
            if P['phi'] == 0 or P['psi'] == 0: continue
            pi, sigma = pi_sigma(n, beta)
            for k in ks:
                pred = (k * pi).denominator == 1 and (k * sigma).denominator == 1
                st, plan = p1_feasible_k(n, beta, k, time_limit=900)
                if st == 'Optimal':
                    got = True
                    assert p1_guarantee_sum(n, beta, plan) == value_sum(n, beta)
                elif st == 'Infeasible':
                    got = False
                else:
                    unknown += 1; print('  unknown', beta, n, k, st, flush=True); continue
                cnt += 1; mism += got != pred
                if got != pred: print('  MISMATCH', beta, n, k, flush=True)
        rows.append(dict(beta=frac_s(beta), n_from=min(ns), n_to=max(ns), ks=ks, cases=cnt, mismatches=mism, unknown=unknown))
        print('B', rows[-1], flush=True)
    out['B'] = rows

def check_C(out):
    rows = []
    for beta in BETAS:
        L = Lper(beta); a = n3(beta); worst1 = Fr(0); worst1k = None; worst2 = Fr(0); cnt = 0
        top = a + min(2 * L, 60)
        for n in range(a, top + 1):
            V = value_sum(n, beta)
            for k in range(1, 13):
                res = construct(n, beta, k)
                assert res is not None, (beta, n, k)
                plan, W1, W2 = res
                assert abs(W1) <= (2 + beta) / (2 * k) and abs(W2) <= beta * A_const(beta) / k
                loss = V - p1_guarantee_sum(n, beta, plan)
                assert 0 <= loss <= C1k(beta, k), (beta, n, k, loss)
                if loss * k > worst1: worst1, worst1k = loss * k, (n, k)
                gam, eta = round_y(n, beta, k)
                loss2 = p2_guarantee_sum(n, beta, gam, eta) - V
                assert 0 <= loss2 <= max(2, beta) * n / k
                worst2 = max(worst2, loss2 * k / n); cnt += 1
        rows.append(dict(beta=frac_s(beta), n3=a, n_to=top, k_max=12, cases=cnt,
                         C1=frac_s(C1k(beta, 1)), worst_k_times_loss1=frac_s(worst1), worst_at=worst1k,
                         worst_k_times_loss2_over_n=frac_s(worst2)))
        print('C', rows[-1], flush=True)
    out['C'] = rows
    # the bet 1 below n3: does the construction exist and meet the bound?
    beta = Fr(1); small = []
    for n in range(7, n3(beta)):
        okn = True
        for k in range(1, 25):
            res = construct(n, beta, k)
            if res is None: okn = False; break
            plan, W1, W2 = res
            loss = value_sum(n, beta) - p1_guarantee_sum(n, beta, plan)
            if loss > C1k(beta, k): okn = False; break
        small.append((n, okn))
    out['C_bet1_small'] = dict(holds_from=min([n for n, ok in small if all(o for m_, o in small if m_ >= n)] or [None]),
                               table=small)
    print('C bet 1 below n3:', out['C_bet1_small']['holds_from'], flush=True)
    # tree check of one constructed strategy per bet
    for beta in BETAS:
        n = n3(beta); plan, W1, W2 = construct(n, beta, 3)
        assert p1_guarantee_tree(n, beta, beh_from_plan(plan)) == p1_guarantee_sum(n, beta, plan)
    out['C_tree'] = True

def check_periods(out):
    rows = []
    for beta in BETAS:
        d2p, L = D2(beta), Lper(beta); start = math.ceil(n1(beta))
        e2row = {nn % d2p: e2(nn, beta) for nn in range(start, start + d2p)}
        e1row = {nn % L: e1(nn, beta) for nn in range(start, start + L)}
        assert all(e2(nn, beta) == e2row[nn % d2p] for nn in range(start, start + 3 * L))
        assert all(e1(nn, beta) == e1row[nn % L] for nn in range(start, start + 3 * L))
        p, q = beta.numerator, beta.denominator
        assert all(D2(beta) % v == 0 for v in e2row.values())
        assert all((2 * (p + q) * (2 * q + p)) % v == 0 for v in e1row.values() if v)
        both = sorted(r for r, v in e1row.items() if v)
        rows.append(dict(beta=frac_s(beta), D2=d2p, L=L, e2_by_res=[e2row[r] for r in range(d2p)],
                         e2_values=sorted(set(e2row.values())), share_phipsi_pos=len(both), e1_values=sorted({v for v in e1row.values() if v}),
                         e1_one=[r for r in both if e1row[r] == 1], bound_e1=2 * (p + q) * (2 * q + p)))
        print('P', rows[-1], flush=True)
    out['periods'] = rows

if __name__ == '__main__':
    which = sys.argv[1:] or ['P', 'A', 'B', 'C']
    try:
        out = json.load(open('check_beta.json'))
    except FileNotFoundError:
        out = {}
    t0 = time.time()
    if 'P' in which: check_periods(out)
    if 'C' in which: check_C(out)
    if 'A' in which: check_A(out)
    if 'B' in which: check_B(out)
    out['seconds_' + ''.join(which)] = round(time.time() - t0)
    json.dump(out, open('check_beta.json', 'w'), indent=1)
    print('done', round(time.time() - t0), 's')
