"""The bet 1, n = 7, a coin of unknown bias: the widest band [1/2 - e, 1/2 + e] of biases for which one coin strategy
of the first player is optimal for every bias in the band is e = 1/6 (Section 6 of the paper).

Every optimal strategy of the first player is a best reply to the optimal strategy y_7 of the second, so a coin
strategy that is optimal for some bias uses with each card only actions that are best replies to y_7. The program
lists these coin strategies (each decision 0, 1, p or 1-p; strategies with the same realisation plan counted once),
and for each one the guarantee n(n-1)g(x_p) = sum over the second player's cards d of the least of the first
player's winnings against her two replies to a bet and her two replies to a check, each a polynomial in p of degree
at most 2, with exact rational coefficients. It keeps those that are optimal at p = 1/2, 1/3 and 2/3, and for these
decides exactly whether optimality extends to the left of 1/3 and to the right of 2/3: near a point the guarantee
equals the sum of the polynomials that are least on that side (by value, then slope, then curvature); optimality
extends to that side if and only if this sum is the constant N(7), since otherwise the guarantee, which never exceeds
N(7), is below it at all but finitely many points near the point. A strategy optimal for every p in a band with
e > 1/6 would be optimal at 1/3 and 2/3 and extend on both sides. With Lemma 10 (x(u) optimal for 1/3 <= u <= 3/4)
this gives R(7; e) = V(7) if and only if e <= 1/6.
Writes seven_band.json. Usage: python3 seven_band.py
"""
import os, sys, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from blocks import y_block, Vstar

n = 7
ONE, ZERO, P, Q = (Fr(1), Fr(0), Fr(0)), (Fr(0),) * 3, (Fr(0), Fr(1), Fr(0)), (Fr(1), Fr(-1), Fr(0))
CHOICES = {'0': ZERO, '1': ONE, 'p': P, '1-p': Q}


def padd(a, b): return tuple(x + y for x, y in zip(a, b))
def pscale(a, s): return tuple(s * x for x in a)
def pev(a, p): return a[0] + a[1] * p + a[2] * p * p
def pslope(a, p): return a[1] + 2 * a[2] * p


def pmul(a, b):
    r = [Fr(0)] * 3
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if x and y:
                assert i + j <= 2
                r[i + j] += x * y
    return tuple(r)


def best_replies():
    """the first player's best actions with each card against y_7: B bet, K check and call, F check and fold"""
    gam, eta = y_block(n)
    out = {}
    for c in range(1, n + 1):
        B = (n - 1) + sum(gam[d] for d in range(1, c)) - 3 * sum(gam[d] for d in range(c + 1, n + 1))
        K = (2 * c - n - 1) + sum(eta[d] for d in range(1, c)) - sum(eta[d] for d in range(c + 1, n + 1))
        F = (2 * c - n - 1) - 2 * sum(eta[d] for d in range(1, c))
        top = max(B, K, F)
        out[c] = {s for s, v in zip('BKF', (B, K, F)) if v == top}
    return out


def card_plans(allowed):
    plans = {}
    for bs, ts in itertools.product(CHOICES, CHOICES):
        b, t = CHOICES[bs], CHOICES[ts]
        nb = padd(ONE, pscale(b, -1))
        plan = (b, pmul(nb, t), pmul(nb, padd(ONE, pscale(t, -1))))
        if all(poly == ZERO for s, poly in zip('BKF', plan) if s not in allowed):
            plans.setdefault(plan, (bs, ts))
    return [(lab, plan) for plan, lab in plans.items()]


def reply_pairs(plan):
    pairs = []
    for d in range(1, n + 1):
        fold = call = chk = bet = ZERO
        for c in range(1, n + 1):
            if c == d:
                continue
            g = 1 if c > d else -1
            B, K, F = plan[c]
            fold = padd(fold, B); call = padd(call, pscale(B, 2 * g))
            chk = padd(chk, pscale(padd(K, F), g)); bet = padd(bet, padd(pscale(K, 2 * g), pscale(F, -1)))
        pairs += [(fold, call), (chk, bet)]
    return pairs


def guarantee(pairs, p):
    return sum(min(pev(a, p), pev(b, p)) for a, b in pairs)


def lower(a, b, p0, side):
    va, vb = pev(a, p0), pev(b, p0)
    if va != vb:
        return a if va < vb else b
    sa, sb = pslope(a, p0), pslope(b, p0)
    if sa != sb:
        return (a if sa < sb else b) if side == 'right' else (a if sa > sb else b)
    return a if a[2] <= b[2] else b


def extends(pairs, p0, side, N):
    tot = ZERO
    for a, b in pairs:
        tot = padd(tot, lower(a, b, p0, side))
    return tot == (N, Fr(0), Fr(0))


def main():
    N = Vstar(n) * n * (n - 1)
    best = best_replies()
    options = {c: card_plans(best[c]) for c in range(1, n + 1)}
    count = dict(coin_strategies=0, optimal_at_half=0, optimal_at_third_and_two_thirds=0,
                 extend_below_third=0, extend_above_two_thirds=0, extend_both=0)
    survivors, survivor_pairs = [], []
    for combo in itertools.product(*[options[c] for c in range(1, n + 1)]):
        count['coin_strategies'] += 1
        plan = {c: combo[c - 1][1] for c in range(1, n + 1)}
        pairs = reply_pairs(plan)
        if guarantee(pairs, Fr(1, 2)) != N:
            continue
        count['optimal_at_half'] += 1
        if guarantee(pairs, Fr(1, 3)) != N or guarantee(pairs, Fr(2, 3)) != N:
            continue
        count['optimal_at_third_and_two_thirds'] += 1
        left, right = extends(pairs, Fr(1, 3), 'left', N), extends(pairs, Fr(2, 3), 'right', N)
        count['extend_below_third'] += left; count['extend_above_two_thirds'] += right
        count['extend_both'] += left and right
        survivor_pairs.append(pairs)
        survivors.append(dict(strategy=['%d: bet %s, call %s' % (c, *combo[c - 1][0]) for c in range(1, n + 1)],
                              extends_below_third=left, extends_above_two_thirds=right))
    assert count['extend_both'] == 0
    # consistency with Lemma 10: some coin strategy is optimal on a grid of [1/3, 2/3]
    grid = [Fr(1, 3) + Fr(i, 180) for i in range(61)]
    on_grid = sum(all(guarantee(pairs, p) == N for p in grid) for pairs in survivor_pairs)
    assert on_grid >= 1
    count['optimal_on_grid_of_band'] = on_grid
    out = dict(n=n, N=str(N), best_replies={c: sorted(best[c]) for c in best},
               options_per_card={c: len(options[c]) for c in options}, counts=count,
               optimal_at_third_and_two_thirds=survivors, widest_band='1/6')
    json.dump(out, open('seven_band.json', 'w'), indent=1)
    print(count)


if __name__ == '__main__':
    main()
