"""The bet 1: the strategies of Ganzfried (2026, Appendix C), evaluated in exact arithmetic and compared with
the strategies x-hat_n (Table 2 of K1) and y_n.

Ganzfried's strategies, as stated in his Appendix C (m = n - 1):
  second player, facing a bet: cards up to floor(m/3)+1 fold, card floor(m/3)+2 calls with probability
      1 - frac(m/3), higher cards call;
  second player, after a check: cards up to floor(m/6) bet, card floor(m/6)+1 bets with probability frac(m/6),
      cards floor(m/6)+2 .. floor(m/2)+1 check, card floor(m/2)+2 bets with probability 1 - frac(m/2),
      higher cards bet;
  first player, odd n: cards up to floor(m/9) bet, card floor(m/9)+1 bets with probability frac(m/9),
      cards up to floor(2m/3)+1 check, card floor(2m/3)+2 bets with probability 1 - frac(2m/3), higher cards
      bet; after a check and a bet, with j = floor(m/6)+1, q(i) = 1 - (betting probability of card i) and
      F = (1/3) sum_{i>j} q(i), he folds below the least card c > j with sum_{j<i<=c} q(i) >= F, calls at c
      with probability 1 - (F - sum_{j<i<c} q(i))/q(c), and calls above c;
  first player, even n: L = ceil(m/9), H = floor(2m/3)+2; cards below L bet, L bets with probability p_L
      (by n mod 18), cards between L and H check, H bets with probability p_H (3/4 if n = 4 mod 6, else 1/4),
      cards above H bet; after a check and a bet he folds below C = ceil((n+2)/3), calls at C with probability
      alpha (1/4 if n = 4 mod 6, else 3/4) and calls above C.
Writes check_ganzfried.json. Usage: python3 check_ganzfried.py [NMAX]   (default 1000)
"""
import os, sys, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from blocks import x_block, y_block, Vstar
from kuhn import p1_guarantee_sum as p1_slow, p2_guarantee_sum as p2_slow

PL = {0: Fr(3, 4), 2: Fr(1, 12), 4: Fr(1, 4), 6: Fr(5, 12), 8: Fr(3, 4), 10: Fr(11, 12), 12: Fr(1, 12),
      14: Fr(5, 12), 16: Fr(7, 12)}

def fl(x): return x.numerator // x.denominator
def frac(x): return x - fl(x)

def g_second(n):
    m = n - 1; gam = {d: Fr(0) for d in range(1, n + 1)}; eta = {d: Fr(0) for d in range(1, n + 1)}
    k = fl(Fr(m, 3))
    for d in range(1, n + 1):
        gam[d] = Fr(0) if d <= k + 1 else (1 - frac(Fr(m, 3)) if d == k + 2 else Fr(1))
    a, b = fl(Fr(m, 6)), fl(Fr(m, 2))
    for d in range(1, n + 1):
        if d <= a: eta[d] = Fr(1)
        elif d == a + 1: eta[d] = frac(Fr(m, 6))
        elif d <= b + 1: eta[d] = Fr(0)
        elif d == b + 2: eta[d] = 1 - frac(Fr(m, 2))
        else: eta[d] = Fr(1)
    return gam, eta

def g_first(n):
    m = n - 1; bet = {}; call = {}
    if n % 2:
        lo, hi = fl(Fr(m, 9)), fl(Fr(2 * m, 3))
        for c in range(1, n + 1):
            if c <= lo: bet[c] = Fr(1)
            elif c == lo + 1: bet[c] = frac(Fr(m, 9))
            elif c <= hi + 1: bet[c] = Fr(0)
            elif c == hi + 2: bet[c] = 1 - frac(Fr(2 * m, 3))
            else: bet[c] = Fr(1)
        j = fl(Fr(m, 6)) + 1
        q = {i: 1 - bet[i] for i in range(1, n + 1)}
        F = sum(q[i] for i in range(j + 1, n + 1)) / 3
        S = Fr(0); c0 = None
        for i in range(j + 1, n + 1):
            if S + q[i] >= F: c0 = i; break
            S += q[i]
        for c in range(1, n + 1):
            if c < c0: call[c] = Fr(0)
            elif c == c0: call[c] = 1 - (F - S) / q[c0]
            else: call[c] = Fr(1)
    else:
        L, H = math.ceil(Fr(m, 9)), fl(Fr(2 * m, 3)) + 2
        pH = Fr(3, 4) if n % 6 == 4 else Fr(1, 4); pL = PL[n % 18]
        for c in range(1, n + 1):
            bet[c] = Fr(1) if c < L else (pL if c == L else (Fr(0) if c < H else (pH if c == H else Fr(1))))
        C = math.ceil(Fr(n + 2, 3)); alpha = Fr(1, 4) if n % 6 == 4 else Fr(3, 4)
        for c in range(1, n + 1):
            call[c] = Fr(0) if c < C else (alpha if c == C else Fr(1))
    return {c: (bet[c], (1 - bet[c]) * call[c], (1 - bet[c]) * (1 - call[c])) for c in range(1, n + 1)}, bet, call

def p1_fast(n, plan):
    """n(n-1) x the first player's guarantee (bet 1), from prefix sums"""
    B = [Fr(0)] + [plan[c][0] for c in range(1, n + 1)]; K = [Fr(0)] + [plan[c][1] for c in range(1, n + 1)]
    F = [Fr(0)] + [plan[c][2] for c in range(1, n + 1)]
    def pref(a):
        out = [Fr(0)] * (n + 1)
        for i in range(1, n + 1): out[i] = out[i - 1] + a[i]
        return out
    PB, PK, PF = pref(B), pref(K), pref(F)
    tot = Fr(0)
    for d in range(1, n + 1):
        Bm, Bp = PB[d - 1], PB[n] - PB[d]; Km, Kp = PK[d - 1], PK[n] - PK[d]; Fm, Fp = PF[d - 1], PF[n] - PF[d]
        fold = Bm + Bp; call = 2 * (Bp - Bm)
        chk = (Kp + Fp) - (Km + Fm); bt = 2 * (Kp - Km) - (Fm + Fp)
        tot += min(fold, call) + min(chk, bt)
    return tot

def p2_fast(n, gam, eta):
    G = [Fr(0)] * (n + 1); E = [Fr(0)] * (n + 1)
    for i in range(1, n + 1): G[i] = G[i - 1] + gam[i]; E[i] = E[i - 1] + eta[i]
    tot = Fr(0)
    for c in range(1, n + 1):
        gm, gp, em, ep = G[c - 1], G[n] - G[c], E[c - 1], E[n] - E[c]
        tot += max((n - 1) + gm - 3 * gp, (2 * c - n - 1) + (em - ep), (2 * c - n - 1) - 2 * em)
    return tot

if __name__ == '__main__':
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    t0 = time.time()
    for n in range(3, 30):   # the fast evaluators against those of kuhn.py
        plan, _, _ = g_first(n); gam, eta = g_second(n)
        assert p1_fast(n, plan) == p1_slow(n, plan) and p2_fast(n, gam, eta) == p2_slow(n, gam, eta)
    out = dict(nmax=NMAX, second_equals_y=[], second_optimal_fail=[], first_optimal_fail=[], first_equals_xhat=[],
               first_differs=[], pure_first=[], pure_xhat=[])
    for n in range(3, NMAX + 1):
        N = Vstar(n) * n * (n - 1)
        gam, eta = g_second(n); yg, ye = y_block(n)
        if gam == yg and eta == ye: out['second_equals_y'].append(n)
        if p2_fast(n, gam, eta) != N: out['second_optimal_fail'].append(n)
        plan, bet, call = g_first(n)
        if p1_fast(n, plan) != N: out['first_optimal_fail'].append(n)
        if plan == x_block(n): out['first_equals_xhat'].append(n)
        else: out['first_differs'].append(n)
        if all(v in (0, 1) for v in list(bet.values()) + list(call.values())): out['pure_first'].append(n)
        if all(v in (0, 1) for t in x_block(n).values() for v in t): out['pure_xhat'].append(n)
    s = lambda xs: f'{len(xs)} values' + (f', e.g. {xs[:12]}' if xs else '')
    print('second player equals y_n for', s(out['second_equals_y']), '; not optimal for', s(out['second_optimal_fail']))
    print('first player optimal fails for', s(out['first_optimal_fail']))
    print('first player equals x-hat_n for', s(out['first_equals_xhat']), '; differs for', s(out['first_differs']))
    print('residues mod 18 where it differs:', sorted({n % 18 for n in out['first_differs']}))
    print('pure first-player strategy (Ganzfried) at residues', sorted({n % 18 for n in out['pure_first']}),
          '; x-hat pure at residues', sorted({n % 18 for n in out['pure_xhat']}))
    out['differs_residues'] = sorted({n % 18 for n in out['first_differs']})
    out['pure_first_residues'] = sorted({n % 18 for n in out['pure_first']})
    for key in ('second_equals_y', 'first_equals_xhat', 'pure_first', 'pure_xhat'):
        out[key + '_count'] = len(out[key]); out[key] = out[key][:60]
    out['seconds'] = round(time.time() - t0)
    json.dump(out, open('check_ganzfried.json', 'w'), indent=1)
    print('done', out['seconds'], 's')
