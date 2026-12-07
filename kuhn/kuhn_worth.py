#!/usr/bin/env python3
"""Computer-assisted steps of the proof of Theorem 10 (Kuhn poker with n cards, ante 1, bet 1):
what randomisation is worth to the first player. Python 3, standard library only; exact
arithmetic. Uses kuhn_verify.py, which must be in the same folder.  Run: python3 kuhn_worth.py

V1(n) is the most the first player can guarantee without randomising, summed over the n(n-1)
deals. Theorem 10: V1(n) = floor(N(n)) - delta(n), delta(n) = 1 if n % 9 is 6 or 7, else 0."""
from fractions import Fraction as Fr
from itertools import product
from math import floor
import kuhn_verify as K
from kuhn_verify import Lin, ge0, gt0, iszero, M0, BET, CALL, FOLD

E = (0, 1, 1, 1, 2, 2, 3, 3, 0)


def V1(n):
    return floor(K.N(n)) - (n % 9 in (6, 7))


# ------------------------------------------------------------ the strategy x^1_n
def sizes(n):
    """n = 9k + rho: x^1_n bets with the lowest p cards, checks and folds with the next q,
    checks and calls with the next s and bets with the highest t."""
    k, rho = divmod(n, 9)
    p = k + 1 if rho == 8 else k
    q = 2 * p + E[rho]
    return p, q, n - 6 * p - E[rho], 3 * p


def strategy(n):
    p, q, s, t = sizes(n)
    return [(1, 0, 0)] * p + [(0, 0, 1)] * q + [(0, 1, 0)] * s + [(1, 0, 0)] * t


def blocks(r):
    """x^1_n and the reply y^1_n of the second player, in blocks with ends linear in m
    (n = 18m + r): she folds to a bet with 1..p and calls above; after a check she bets with
    1..d1 and d2+1..n, where d1 = p + q - ceil(s/2) and d2 = p + q + ceil((s-1)/2)."""
    rho = r % 9
    n = Lin(18, r)
    p = Lin(2, r // 9 + (rho == 8))
    q, t = 2 * p + E[rho], 3 * p
    s = n - p - q - t                              # s = 6m + b with b whole
    half, half1 = Lin(3, -((-s.b) // 2)), Lin(3, -((1 - s.b) // 2))
    one = Lin(0, 1)
    his = [(one, p, (1, 0, 0)), (p + 1, p + q, (0, 0, 1)), (p + q + 1, p + q + s, (0, 1, 0)),
           (p + q + s + 1, n, (1, 0, 0))]
    d1, d2 = p + q - half, p + q + half1
    hers = [(one, p, (0, 1)), (p + 1, d1, (1, 1)), (d1 + 1, d2, (1, 0)), (d2 + 1, n, (1, 1))]
    return n, his, hers


def check_lower(r):
    n, his, hers = blocks(r)
    K.tiles(his, n)
    K.tiles(hers, n)
    for i, k, lo, hi in K.stretches(hers, his):
        for d in (lo, hi):
            for val, pr in zip(K.her_values(his, k, d), hers[i][2]):
                assert ge0(Lin() - val) if pr == 1 else ge0(val), (r, i, k)
    for m in range(M0, M0 + 4):                     # n(n-1) times the payoff is quadratic in m
        nn = 18 * m + r
        x, y = K.to_cards(his, m), K.to_cards(hers, m)
        assert x == [tuple(Fr(v) for v in a) for a in strategy(nn)]
        assert K.payoff(nn, x, y) == V1(nn), (r, m)


# ------------------------------------------------------------ the upper bound for r = 6 and 16
WANT = [{BET, FOLD}, {BET, FOLD}, {CALL, FOLD}, {CALL, FOLD}, {CALL, FOLD}, {CALL}, {BET, CALL}]


def check_losses(r, f):
    """His best actions against y_n on her seven blocks are WANT; every other action loses
    more than f, except betting and checking-folding with the card of the sixth block when
    r = 16, which lose exactly 1/2."""
    n, hers = Lin(18, r), K.her_blocks(r)
    for i, (lo, hi, _) in enumerate(hers):
        assert gt0(hi - lo + 1), (r, i)
        for c in (lo, hi):
            val = K.his_values(n, hers, i, c)
            for b in WANT[i]:
                for a in range(3):
                    if a in WANT[i]:
                        assert iszero(val[a] - val[b]), (r, i, a)
                    elif r == 16 and i == 5:
                        assert iszero(val[b] - val[a] - Fr(1, 2)), (r, i, a)
                    else:
                        assert gt0(val[b] - val[a] - f), (r, i, a)


def lists(n):
    m, r = divmod(n, 18)
    out = []
    for i, (lo, hi, _) in enumerate(K.her_blocks(r)):
        out += [WANT[i]] * int(hi.at(m) - lo.at(m) + 1)
    return out


if __name__ == '__main__':
    # 1. x^1_n guarantees V1(n): symbolically for n >= 18 M0, card by card below
    for r in range(18):
        check_lower(r)
    for n in range(3, 18 * M0):
        assert K.lower(n, strategy(n)) == V1(n), n
    print(f'1. x^1_n guarantees floor(N) - delta for every r and m >= {M0}, and card by card '
          f'for n = 3..{18 * M0 - 1}')
    # 2. the fractional parts of N(n), which decide the reductions to Lemma 18 and Theorem 7
    fr = {r: K.N(r + 18) - floor(K.N(r + 18)) for r in range(18)}
    assert all(K.N(r + 18 * m) - floor(K.N(r + 18 * m)) == fr[r]
               for r in range(18) for m in range(6))
    assert [r for r in range(18) if fr[r] == 0] == [1, 7, 11, 13, 15]
    assert fr[6] == Fr(1, 6) and fr[16] == Fr(1, 2)
    print('2. N - floor(N) by remainder:', {r: str(v) for r, v in fr.items()})
    # 3. r = 6, 16: his best actions against y_n, and the losses of the other actions
    for r in (6, 16):
        check_losses(r, fr[r])
        for n in range(r, 18 * M0 + r, 18):
            o = K.his_options(n, K.her_strategy(n))
            assert K.best_sets(n, K.her_strategy(n)) == lists(n), n
            T = n - floor(Fr(n - 1, 2))
            for c in range(1, n + 1):
                for a in range(3):
                    loss = max(o[c - 1]) - o[c - 1][a]
                    assert (loss == 0 or loss > fr[r]
                            or (r == 16 and c == T and loss == Fr(1, 2))), (n, c, a)
    print('3. r = 6, 16: his best actions against y_n, and the losses of the others, are as '
          'stated in the proof')
    # 4. independent check: every pure strategy that loses at most N - floor(N) against y_n
    pure = {BET: (1, 0, 0), CALL: (0, 1, 0), FOLD: (0, 0, 1)}
    for n in (6, 16):
        T = n - floor(Fr(n - 1, 2))
        opts = [sorted(s | ({BET, FOLD} if (n % 18 == 16 and c == T) else set()))
                for c, s in enumerate(lists(n), 1)]
        best = max(K.lower(n, [pure[a] for a in ch]) for ch in product(*opts))
        assert best == V1(n) < floor(K.N(n)), n
    print('4. n = 6 and 16: no pure strategy that loses at most N - floor(N) against y_n '
          'guarantees floor(N)')
