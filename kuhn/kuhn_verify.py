#!/usr/bin/env python3
"""Computer-assisted steps of the proofs of Theorems 6-8 (Kuhn poker with n cards, ante 1, bet 1).
Python 3, standard library only; all arithmetic is exact.      Run:  python3 kuhn_verify.py

Cards 1..n. First player: x(c) = (bet, check-call, check-fold) chances with card c. Second player:
y(d) = (call, bet after a check) chances with card d. Values are the first player's winnings summed
over the n(n-1) deals; N(n) = kappa - n(n+1)/18 is the value claimed in Theorem 6."""
from fractions import Fraction as Fr
from itertools import product
from math import floor

KAPPA = {0: Fr(1, 2), 1: Fr(1, 9), 2: Fr(1, 2), 3: Fr(1, 3), 4: Fr(11, 18), 5: Fr(1, 3)}
BET, CALL, FOLD = 0, 1, 2


def N(n):
    return KAPPA[n % 6] - Fr(n * (n + 1), 18)


# ------------------------------------------------------------ Lemma 1: exact payoffs for one n
def his_options(n, y):
    """His winnings with each card c, summed over her cards: bet, check-call, check-fold."""
    out = []
    for c in range(1, n + 1):
        Gm, Gp = sum(v[0] for v in y[:c - 1]), sum(v[0] for v in y[c:])
        Bm, Bp = sum(v[1] for v in y[:c - 1]), sum(v[1] for v in y[c:])
        out.append(((n - 1) + Gm - 3 * Gp, (2 * c - n - 1) + Bm - Bp, (2 * c - n - 1) - 2 * Bm))
    return out


def her_options(n, x):
    """His winnings against each card d of hers, summed over his cards: (fold, call) after a
    bet and (check, bet) after a check."""
    out = []
    for d in range(1, n + 1):
        Bm, Km, Fm = (sum(v[i] for v in x[:d - 1]) for i in range(3))
        Bp, Kp, Fp = (sum(v[i] for v in x[d:]) for i in range(3))
        out.append((Bp + Bm, 2 * Bp - 2 * Bm, (Kp + Fp) - (Km + Fm), 2 * Kp - 2 * Km - Fp - Fm))
    return out


def lower(n, x):                      # what x guarantees: she replies best with every card
    return sum(min(f, c) + min(k, b) for f, c, k, b in her_options(n, x))


def upper(n, y):                      # the most he can win against y
    return sum(max(o) for o in his_options(n, y))


# ------------------------------------------------------------ the strategies of Theorem 6
def her_strategy(n):
    """y_n: calls with the top lam = 2(n-1)/3 cards, bets after a check with the bottom
    mu = (n-1)/6 and the top nu = (n-1)/2 cards, the card next to a block taking the
    fractional part."""
    lam, mu, nu = Fr(2 * (n - 1), 3), Fr(n - 1, 6), Fr(n - 1, 2)
    call, bet = [Fr(0)] * n, [Fr(0)] * n
    for d in range(n - floor(lam), n):
        call[d] = Fr(1)
    call[n - floor(lam) - 1] += lam - floor(lam)
    for d in range(floor(mu)):
        bet[d] = Fr(1)
    bet[floor(mu)] += mu - floor(mu)
    for d in range(n - floor(nu), n):
        bet[d] = Fr(1)
    bet[n - floor(nu) - 1] += nu - floor(nu)
    return list(zip(call, bet))


# Table 2, n = 18m + r: (p0, f0, q0, a, b, c) with P = 2m+p0, F = 6m+f0, Q = 12m+q0. He bets with
# 1..P-1; with P he bets with chance a, else checks and folds; he checks and folds with P+1..F-1;
# with F he checks and calls with chance b, else checks and folds; he checks and calls with
# F+1..Q-1; with Q he bets with chance c, else checks and calls; he bets with Q+1..n.
TABLE2 = {0: (0, 1, 1, '3/4', '3/4', '1/4'), 1: (0, 1, 1, '1', '0', '0'),
          2: (1, 2, 2, '1/12', '3/4', '1/4'), 3: (0, 2, 3, '1', '1/3', '0'),
          4: (1, 2, 4, '1/4', '1/4', '3/4'), 5: (1, 2, 4, '1/3', '0', '0'),
          6: (1, 3, 5, '5/12', '3/4', '1/4'), 7: (1, 3, 5, '2/3', '0', '0'),
          8: (1, 4, 6, '3/4', '3/4', '1/4'), 9: (1, 4, 6, '1', '2/3', '0'),
          10: (1, 4, 8, '11/12', '1/4', '3/4'), 11: (1, 4, 8, '1', '0', '0'),
          12: (2, 5, 9, '1/12', '3/4', '1/4'), 13: (1, 5, 10, '1', '0', '0'),
          14: (2, 6, 10, '5/12', '3/4', '1/4'), 15: (2, 6, 10, '2/3', '2/3', '0'),
          16: (2, 6, 12, '7/12', '1/4', '3/4'), 17: (2, 6, 12, '2/3', '0', '0')}
X3 = [(0, 0, 1), (0, Fr(1, 3), Fr(2, 3)), (0, 1, 0)]       # n = 3, where Table 2 does not apply


class Lin:
    """a*m + b, exact."""
    def __init__(self, a=0, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, Lin) else Lin(0, o)
        return Lin(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, Lin) else Lin(0, o)
        return Lin(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return Lin(0, o) - self

    def __mul__(self, k):
        return Lin(self.a * k, self.b * k)
    __rmul__ = __mul__

    def at(self, m):
        return self.a * m + self.b


M0 = 2                                   # the symbolic checks are made for every integer m >= M0


def ge0(v):                              # v(m) >= 0 for every m >= M0
    return v.a >= 0 and v.at(M0) >= 0


def gt0(v):                              # v(m) > 0 for every m >= M0
    return v.a >= 0 and v.at(M0) > 0


def iszero(v):
    return v.a == 0 and v.b == 0


def his_blocks(r):
    p0, f0, q0, a, b, c = TABLE2[r]
    a, b, c = Fr(a), Fr(b), Fr(c)
    n, P, F, Q = Lin(18, r), Lin(2, p0), Lin(6, f0), Lin(12, q0)
    return [(Lin(0, 1), P - 1, (1, 0, 0)), (P, P, (a, 0, 1 - a)), (P + 1, F - 1, (0, 0, 1)),
            (F, F, (0, b, 1 - b)), (F + 1, Q - 1, (0, 1, 0)), (Q, Q, (c, 1 - c, 0)),
            (Q + 1, n, (1, 0, 0))]


def her_blocks(r):
    """y_n in blocks with ends linear in m (n = 18m + r); for m >= 1 the order below holds."""
    n = Lin(18, r)
    fl = {k: floor(Fr(k * (r - 1), 6)) for k in (4, 1, 3)}     # lam, mu, nu = (k/6)(n-1)
    fr = {k: Fr(k * (r - 1), 6) - fl[k] for k in (4, 1, 3)}
    U, V, W = Lin(12, fl[4]), Lin(3, fl[1]), Lin(9, fl[3])     # floor(lam), floor(mu), floor(nu)
    one = Lin(0, 1)
    return [(one, V, (0, 1)), (V + 1, V + 1, (0, fr[1])), (V + 2, n - U - 1, (0, 0)),
            (n - U, n - U, (fr[4], 0)), (n - U + 1, n - W - 1, (1, 0)),
            (n - W, n - W, (1, fr[3])), (n - W + 1, n, (1, 1))]


def to_cards(blocks, m):
    out = []
    for lo, hi, pr in blocks:
        k = hi.at(m) - lo.at(m) + 1
        assert k >= 0
        out += [tuple(Fr(v) for v in pr)] * int(k)
    return out


def his_strategy(n):
    """x_n from Table 2 (n >= 4), or the strategy X3 for n = 3."""
    if n == 3:
        return X3
    m, r = divmod(n, 18)
    return to_cards(his_blocks(r), m)


def tiles(blocks, n):
    """The blocks tile 1..n for every m >= M0, each being non-empty for all m or empty for all."""
    assert iszero(blocks[0][0] - 1) and iszero(blocks[-1][1] - n)
    assert all(iszero(blocks[i + 1][0] - blocks[i][1] - 1) for i in range(len(blocks) - 1))
    assert all(gt0(hi - lo + 1) or iszero(hi - lo + 1) for lo, hi, _ in blocks)


def masses(blocks, k, at):
    """Chances summed over the cards of `blocks` below and above card `at` (in block k)."""
    w = len(blocks[0][2])
    below, above = [Lin()] * w, [Lin()] * w
    for j, (lo, hi, pr) in enumerate(blocks):
        for i in range(w):
            if j < k:
                below[i] = below[i] + (hi - lo + 1) * pr[i]
            elif j > k:
                above[i] = above[i] + (hi - lo + 1) * pr[i]
            else:
                below[i] = below[i] + (at - lo) * pr[i]
                above[i] = above[i] + (hi - at) * pr[i]
    return below, above


def stretches(S1, S2):
    """The non-empty intersections (i, k, lo, hi) of blocks of S1 and S2 for every m >= M0;
    fails if the order of two block ends is not the same for every m >= M0."""
    out = []
    for i, (a1, b1, _) in enumerate(S1):
        for k, (a2, b2, _) in enumerate(S2):
            if not ge0(b1 - a1) or not ge0(b2 - a2):
                continue
            assert (ge0(a1 - a2) or ge0(a2 - a1)) and (ge0(b2 - b1) or ge0(b1 - b2)), 'order'
            lo = a1 if ge0(a1 - a2) else a2
            hi = b1 if ge0(b2 - b1) else b2
            if ge0(hi - lo):
                out.append((i, k, lo, hi))
            else:
                assert ge0(lo - hi - 1), 'order'
    return out


def his_values(n, hers, i, c):
    (Gm, Bm), (Gp, Bp) = masses(hers, i, c)
    return ((n - 1) + Gm - 3 * Gp, (2 * c - n - 1) + Bm - Bp, (2 * c - n - 1) - 2 * Bm)


def her_values(his, k, d):
    (Bm, Km, Fm), (Bp, Kp, Fp) = masses(his, k, d)
    return Bp - 3 * Bm, Kp - Km - 2 * Fp                     # z(d), w(d)


def check_best_replies(r):
    """Every action of x_n and of y_n is a best reply to the other strategy, at both ends of
    every stretch, for every m >= M0."""
    n, his, hers = Lin(18, r), his_blocks(r), her_blocks(r)
    tiles(his, n)
    tiles(hers, n)
    for i, k, lo, hi in stretches(hers, his):                   # her side
        call, bet = hers[i][2]
        for d in (lo, hi):
            for val, pr in zip(her_values(his, k, d), (call, bet)):
                ok = ge0(Lin() - val) if pr == 1 else ge0(val) if pr == 0 else iszero(val)
                assert ok, (r, 'her card', d.a, d.b)
    for k, i, lo, hi in stretches(his, hers):                   # his side
        for c in (lo, hi):
            val = his_values(n, hers, i, c)
            for act in range(3):
                if his[k][2][act] != 0:
                    assert all(ge0(val[act] - val[alt]) for alt in range(3)), (r, 'his card')


def payoff(n, x, y):
    o = his_options(n, y)
    return sum(sum(x[c][a] * o[c][a] for a in range(3)) for c in range(n))


def check_best_sets(r):
    """r = 7 or 15: his best actions against y_n on each of her blocks, for every m >= M0."""
    n, hers = Lin(18, r), her_blocks(r)
    want = ([{BET, FOLD}, {BET, CALL, FOLD}] if r == 7 else [{BET, FOLD}, {BET, FOLD}]) \
        + [{CALL, FOLD}] * 4 + [{BET, CALL}]
    for i, (lo, hi, _) in enumerate(hers):
        assert gt0(hi - lo + 1)
        for c in (lo, hi):
            val = his_values(n, hers, i, c)
            for a in range(3):
                for b in range(3):
                    if a in want[i] and b in want[i]:
                        assert iszero(val[a] - val[b]), (r, i, a, b)
                    elif a in want[i]:
                        assert gt0(val[a] - val[b]), (r, i, a, b)


def claimed_sets(n):
    """The same lists card by card (proof of Theorem 7): j = (n-1)/6 or (n-3)/6."""
    if n % 18 == 7:
        j = (n - 1) // 6
        return [{BET, FOLD}] * j + [{BET, CALL, FOLD}] + [{CALL, FOLD}] * (2 * j) \
            + [{BET, CALL}] * (3 * j)
    j = (n - 3) // 6
    return [{BET, FOLD}] * (j + 1) + [{CALL, FOLD}] * (2 * j + 1) + [{BET, CALL}] * (3 * j + 1)


def best_sets(n, y):
    return [{a for a in range(3) if o[a] == max(o)} for o in his_options(n, y)]


def check_lemma17(r):
    """r = 11 or 15: against x_n, z(d) > 0 and w(d) < 0 for every d <= P, every m >= M0."""
    his, P = his_blocks(r), Lin(2, TABLE2[r][0])
    for k, (lo, hi, _) in enumerate(his):
        if not ge0(P - lo) or not ge0(hi - lo):
            continue
        top = hi if ge0(P - hi) else P
        for d in (lo, top):
            z, w = her_values(his, k, d)
            assert gt0(z) and gt0(Lin() - w), (r, k)


if __name__ == '__main__':
    # 1. Theorem 6 for n >= 18 M0: best replies to each other, and the payoff is N(n)
    for r in range(18):
        check_best_replies(r)
        for m in range(M0, M0 + 4):       # n(n-1) times the payoff is quadratic in m
            n = 18 * m + r
            assert payoff(n, his_strategy(n), her_strategy(n)) == N(n)
            assert to_cards(her_blocks(r), m) == her_strategy(n)
    print(f'1. for every r and every m >= {M0}: x_n and y_n are best replies to each other '
          f'and their payoff is N(n)')
    # 2. Theorem 6 for smaller n, card by card: both strategies guarantee N(n)
    for n in range(3, 18 * M0):
        assert lower(n, his_strategy(n)) == N(n) == upper(n, her_strategy(n)), n
    print(f'2. every n from 3 to {18 * M0 - 1}: x_n guarantees N(n) and y_n holds him to N(n)')
    # 3. which of these strategies do not randomise
    pure1 = [r for r in range(18) if all(Fr(v) in (0, 1) for v in TABLE2[r][3:])]
    pure2 = [s for s in range(6) if all(Fr(k * (s - 1), 6).denominator == 1 for k in (4, 1, 3))]
    assert pure1 == [1, 11, 13] and pure2 == [1]
    print('3. x_n does not randomise when n % 18 is in', pure1, 'and y_n when n % 6 is in', pure2)
    # 4. Lemma 18: N(n) is a whole number only for these remainders of n on division by 18
    whole = [r for r in range(18) if N(r + 18).denominator == 1]
    assert all((N(r + 18 * m).denominator == 1) == (r in whole) for r in range(18)
               for m in range(4))
    print('4. N(n) is a whole number exactly when n % 18 is in', whole)
    # 5. Theorem 7, r = 7 and 15: his best actions against y_n, symbolically and for small n
    for r in (7, 15):
        check_best_sets(r)
    for n in (7, 15, 25, 33):
        assert best_sets(n, her_strategy(n)) == claimed_sets(n), n
    print('5. r = 7, 15: his best actions against y_n are those listed in the proof, for every n')
    # 6. Theorem 8, r = 11 and 15: the hypotheses of Lemma 17 for x_n
    for r in (11, 15):
        check_lemma17(r)
    for n in (11, 15, 29, 33):
        x, P = his_strategy(n), 2 * (n // 18) + TABLE2[n % 18][0]
        assert x[P - 1][BET] > 0 and x[P][FOLD] > 0, n
        assert all(o[1] > o[0] and o[3] < o[2] for o in her_options(n, x)[:P]), n
    print('6. r = 11, 15: x_n satisfies the hypotheses of Lemma 17, for every n')
    # 7. independent checks by enumeration of every strategy without randomisation, small n
    pures1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for n in range(3, 12):
        best = max(lower(n, [pures1[a] for a in s]) for s in product(range(3), repeat=n))
        assert (best == N(n)) == (n % 18 in (1, 11, 13)), n
    pures2 = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for n in range(3, 9):
        best = min(upper(n, [pures2[a] for a in s]) for s in product(range(4), repeat=n))
        assert (best == N(n)) == (n % 6 == 1), n
    print('7. enumeration: without randomising, the first player attains the value for n = 3..11 '
          'only at 11, the second for n = 3..8 only at 7')
