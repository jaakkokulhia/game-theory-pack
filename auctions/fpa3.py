#!/usr/bin/env python3
"""Checks for Part I of the paper
'Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous Benchmarks':
the symmetric pure equilibria of the first-price auction with three bidders.
Python 3, standard library only:      python3 fpa3.py      (writes fpa3.json)
Model: n bidders; values i.i.d. uniform on {0,...,x}; bids in {0,...,x}; the highest bid wins and
pays its bid; ties are broken uniformly at random.  S = x + 1.  For a bidding function beta and a
bid b, L(b) and H(b) count the values whose bid is below b and at most b.  All arithmetic is exact
(integers and fractions), and every step stops with an error if a check fails."""
import json
import os
import sys
import time
from fractions import Fraction as F
from itertools import product
from math import comb


# ---------------------------------------------------------------- win probabilities and payoffs

def win_tiesum(L, H, S, n):
    """probability that bid b wins against n-1 opponents: k of them tie with it, j = 0..n-1"""
    pl, pe = F(L, S), F(H - L, S)
    return sum(comb(n - 1, k) * pe ** k * pl ** (n - 1 - k) / (k + 1) for k in range(n))


def W(L, H, n):
    """n S^(n-1) times the win probability; for n = 3 this is Q = L^2 + LH + H^2"""
    return sum(H ** i * L ** (n - 1 - i) for i in range(n))


def counts(beta, S):
    """the lists L_b and H_b, b = 0..S-1, of a bidding function given as a sequence of bids"""
    c = [0] * S
    for b in beta:
        c[b] += 1
    L, H, run = [], [], 0
    for b in range(S):
        L.append(run)
        run += c[b]
        H.append(run)
    return L, H


def is_eq_tiesum(beta, x):
    """three bidders: does beta give every value a best reply?  Win probabilities times 6 S^2 are
    taken from the tie rule itself: both rivals below 6, one tie 3 for each order, double tie 2"""
    S = x + 1
    L, H = counts(beta, S)
    w = [6 * L[b] ** 2 + 6 * L[b] * (H[b] - L[b]) + 2 * (H[b] - L[b]) ** 2 for b in range(S)]
    for v in range(S):
        own = (v - beta[v]) * w[beta[v]]
        for b in range(S):
            if (v - b) * w[b] > own:
                return False
    return True


def theorem(x):
    """the symmetric pure equilibria that Theorem 2 asserts"""
    if x == 3:
        return [(0, 0, 1, 1)]
    if x % 3 == 0 and x > 0:
        return []
    return [tuple(2 * v // 3 for v in range(x + 1))]


# ---------------------------------------------------------------- weakly dominated bids

def pay_pure(v, b, r1, r2):
    """six times the payoff of value v bidding b against the rival bids r1 and r2"""
    top = max(r1, r2)
    if b != top:
        return 6 * (v - b) if b > top else 0
    return 6 * (v - b) // (1 + (r1 == b) + (r2 == b))


def undominated(v, x):
    """the bids of value v that no other bid weakly dominates, over all pairs of rival bids"""
    pairs = [(r1, r2) for r1 in range(x + 1) for r2 in range(x + 1)]
    pay = [[pay_pure(v, b, r1, r2) for r1, r2 in pairs] for b in range(x + 1)]
    return [b for b in range(x + 1)
            if not any(bb != b and pay[bb] != pay[b] and all(q >= p for p, q in zip(pay[b], pay[bb]))
                       for bb in range(x + 1))]


def unique_reply(v, b, r, x):
    """b is the only best reply of value v when both rivals bid r"""
    return all(pay_pure(v, b, r, r) > pay_pure(v, bb, r, r) for bb in range(x + 1) if bb != b)


# ---------------------------------------------------------------- exhaustive searches

def monotone(x):
    """all nondecreasing beta with beta(0) = 0 and beta(v) <= v - 1 for v >= 1"""
    out = []

    def rec(pre):
        v = len(pre)
        if v == x + 1:
            out.append(tuple(pre))
            return
        for b in range(pre[-1], v):
            rec(pre + [b])
    rec([0])
    return out


def block_search(x, n):
    """all symmetric equilibria for n bidders among nondecreasing beta with beta(0) = 0 and
    beta(v) <= v - 1 (v >= 1), built block by block (a block: the values with a common bid).  A
    partial assignment is dropped when an assigned value has a profitable deviation to a bid at most
    one above the highest bid used; that bid's win probability is bounded below by counting the
    values assigned so far, a bound which is exact once all values are assigned."""
    S = x + 1
    out, blocks = [], []                              # blocks: (bid, L, H)

    def ok(final):
        last, Hend = blocks[-1][0], blocks[-1][2]
        top = x if final else last + 1
        Ws, k = [], 0
        for b in range(top + 1):
            while k < len(blocks) and blocks[k][0] < b:
                k += 1
            if k < len(blocks) and blocks[k][0] == b:
                Ws.append(W(blocks[k][1], blocks[k][2], n))
            else:
                below = blocks[k - 1][2] if k else 0
                Ws.append(W(below, below, n))
        for bb, l, h in blocks:                       # by single crossing the block ends suffice
            for v in {l, h - 1}:
                own = (v - bb) * Ws[bb]
                for b in range(min(top, v) + 1):
                    if (v - b) * Ws[b] > own:
                        return False
        return True

    def rec():
        H = blocks[-1][2]
        if H == S:
            if ok(True):
                out.append(tuple(bb for bb, l, h in blocks for _ in range(h - l)))
            return
        for b in range(blocks[-1][0] + 1, H):          # the next value, H, bids at most H - 1
            for c in range(1, S - H + 1):
                blocks.append((b, H, H + c))
                if ok(False):
                    rec()
                blocks.pop()

    for c in range(1, S + 1):
        blocks.append((0, 0, c))
        if c == S:
            if ok(True):
                out.append(tuple([0] * S))
        elif ok(False):
            rec()
        blocks.pop()
    return out


def strict_equilibrium(beta, x):
    """three bidders, closed form: True if beta(v) is the only best reply of every value v"""
    S = x + 1
    L, H = counts(beta, S)
    Q = [W(L[b], H[b], 3) for b in range(S)]
    for v in range(S):
        own = (v - beta[v]) * Q[beta[v]]
        for b in range(S):
            if b != beta[v] and (v - b) * Q[b] >= own:
                return False
    return True


# ---------------------------------------------------------------- polynomials with exact coefficients

VARS = ('k', 'c', 't', 's', 'H', 'e', 'd', 'm', 'j', 'v', 'b', 'Q0', 'Q1', 'L')


class Poly:
    """polynomials in the variables VARS with rational coefficients"""

    def __init__(self, terms=None):
        self.terms = {e: F(a) for e, a in (terms or {}).items() if a != 0}

    @staticmethod
    def const(a):
        return Poly({(0,) * len(VARS): a})

    @staticmethod
    def var(name):
        e = [0] * len(VARS)
        e[VARS.index(name)] = 1
        return Poly({tuple(e): 1})

    @staticmethod
    def lift(a):
        return a if isinstance(a, Poly) else Poly.const(a)

    def __add__(self, other):
        r = dict(self.terms)
        for e, a in Poly.lift(other).terms.items():
            r[e] = r.get(e, 0) + a
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: -a for e, a in self.terms.items()})

    def __sub__(self, other):
        return self + (-Poly.lift(other))

    def __rsub__(self, other):
        return Poly.lift(other) - self

    def __mul__(self, other):
        r = {}
        for e1, a1 in self.terms.items():
            for e2, a2 in Poly.lift(other).terms.items():
                e = tuple(i + j for i, j in zip(e1, e2))
                r[e] = r.get(e, 0) + a1 * a2
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, p):
        r = Poly.const(1)
        for _ in range(p):
            r = r * self
        return r

    def __eq__(self, other):
        return (self - Poly.lift(other)).terms == {}

    def subs(self, name, q):
        """substitute the polynomial q for the variable name"""
        i = VARS.index(name)
        r = Poly()
        for e, a in self.terms.items():
            rest = list(e)
            rest[i] = 0
            r = r + Poly({tuple(rest): a}) * q ** e[i]
        return r

    def certified_positive(self):
        """every coefficient is nonnegative and the constant term is positive, so the polynomial is
        positive wherever all its variables are nonnegative"""
        zero = (0,) * len(VARS)
        return self.terms.get(zero, 0) > 0 and all(a >= 0 for a in self.terms.values())


def symbolic_checks():
    k, c, t, s, H, e, d, m, j = (Poly.var(n) for n in VARS[:9])
    v, b, Q0, Q1 = (Poly.var(n) for n in VARS[9:13])
    done = []

    def check(name, cond):
        assert cond, name
        done.append(name)

    def Q(L, Hh):
        return L * L + L * Hh + Hh * Hh

    L = Poly.var('L')
    check('Lemma 1', 3 * (L * L + L * (H - L)) + (H - L) ** 2 == Q(L, H))
    Qn = 3 * H * H + 3 * H * c + c * c                 # the next block {H,...,H+c-1}
    check('next block Q', Q(H, H + c) == Qn)
    check('(iv) gap', 3 * (H + c) ** 2 - Qn == c * (3 * H + 2 * c))
    check('(iii) form', e * Qn - (e + d - 1) * 3 * H * H == e * c * (3 * H + c) - 3 * (d - 1) * H * H)
    check('(iv) form', (e + c - 1) * Qn - (e + c - 2) * 3 * (H + c) ** 2
          == 3 * (H + c) ** 2 - (e + c - 1) * c * (3 * H + 2 * c))
    # no jump: c >= 3 is impossible
    check('no-jump identity', 6 * H + 3 * c - (c - 1) * (3 * H + 2 * c)
          == -(3 * H * (c - 3) + c * (2 * c - 5)))
    check('no-jump c >= 3', (3 * H * (c - 3) + c * (2 * c - 5)).subs('c', 3 + t).certified_positive())
    # the two states of the pattern
    QE = Q(3 * k, 3 * k + 2)
    QO = Q(3 * k + 2, 3 * k + 3)
    check('Q of block {3k,3k+1}', QE == 27 * k * k + 18 * k + 4)
    check('Q of block {3k+2}', QO == 27 * k * k + 45 * k + 19)
    # state O_k: bid 2k+1, block {3k+2}; M = e = k + 1 for d = 1
    HO = 3 * k + 3
    QnO = Qn.subs('H', HO)
    check('O: (ii) fails for c = 1', (k + 2) * QO - (k + 1) * QnO.subs('c', Poly.const(1))
          == 9 * k * k + 9 * k + 1)
    fO = (k + c) * c * (3 * HO + 2 * c) - 3 * (HO + c) ** 2
    check('O: (iv) fails for c >= 3', fO.subs('c', 3 + t).certified_positive())
    check('O: no jump', (3 * HO * HO - k * (6 * HO + 4)) == 9 * k * k + 32 * k + 27)
    check('O: Q for c = 1', QnO.subs('c', Poly.const(1)) == 27 * k * k + 63 * k + 37)
    check('O: display (iv)', (k + 3 + t) * (3 + t) * (9 * k + 15 + 2 * t) - 3 * (3 * k + 6 + t) ** 2
          == fO.subs('c', 3 + t)
          == 27 + 18 * k + 72 * t + 57 * k * t + 9 * k * k * t + 24 * t * t + 11 * k * t * t
          + 2 * t ** 3)
    # state E_k: bid 2k, block {3k,3k+1}; M = e = k + 1 for d = 1
    HE = 3 * k + 2
    QnE = Qn.subs('H', HE)
    check('E: (i) fails for c >= 2, k >= 1',
          (k * QnE - (k + 1) * QE).subs('c', 2 + t).subs('k', 1 + s).certified_positive())
    check('E: no jump', (3 * HE * HE - k * (6 * HE + 4)) == 9 * k * k + 20 * k + 12)
    check('E: display (i)', (k * QnE - (k + 1) * QE).subs('c', 2 + t).subs('k', 1 + s)
          == 11 + 24 * s + 9 * s * s + (19 + 28 * s + 9 * s * s) * t + (1 + s) * t * t)
    # state E_0 and the branch {2,3} at bid 1
    g = c * c * (6 + 2 * c) - 3 * (2 + c) ** 2
    check('E0: (iv) fails for c >= 3', g.subs('c', 3 + t).certified_positive())
    check('E0: display (iv)', g.subs('c', 3 + t) == 33 + 60 * t + 21 * t * t + 2 * t ** 3)
    check('E0 branch: Q of the next block', Qn.subs('H', Poly.const(4)) == 48 + 12 * c + c * c)
    check('E0 branch: (i) fails for d = 1', (Qn.subs('H', Poly.const(4)) - 2 * 28)
          .subs('c', 1 + t).certified_positive())
    check('E0 branch: Q of {2,3}', Q(Poly.const(2), Poly.const(4)) == 28)
    check('E0 branch: no jump', (3 * 16 - 1 * (6 * 4 + 4)) > 0)
    # thresholds of the candidate
    QE1 = QE.subs('k', k + 1)
    check('Q step even', QO - QE == 27 * k + 15)
    check('Q step odd', QE1 - QO == 27 * k + 30)
    check('payoff step', (v - b - 1) * Q1 - (v - b) * Q0 == (v - b) * (Q1 - Q0) - Q1)
    check('tau even', QO == (k + 1) * (27 * k + 15) + (3 * k + 4))
    check('tau odd', QE1 == (k + 1) * (27 * k + 30) + (15 * k + 19))
    check('tau even fraction < 1', (27 * k + 15 - (3 * k + 4)).certified_positive())
    check('tau odd fraction < 1', (27 * k + 30 - (15 * k + 19)).certified_positive())
    S1, S2 = 3 * m + 2, 3 * m + 3
    QB1, QB2 = QE.subs('k', m), QO.subs('k', m)
    check('top x = 3m+1', 3 * S1 * S1 - (m + 1) * (3 * S1 * S1 - QB1) == 9 * m * m + 10 * m + 4)
    check('top x = 3m+2', 3 * S2 * S2 - (m + 1) * (3 * S2 * S2 - QB2) == 18 * m * m + 37 * m + 19)
    # x = 3m: the highest value alone at bid 2m prefers bid 2m - 1
    Qalone, Qbelow = Q(3 * m, 3 * m + 1), Q(3 * m - 1, 3 * m)
    check('alone: Q', Qalone == 27 * m * m + 9 * m + 1 and Qbelow == 27 * m * m - 9 * m + 1)
    gain = (m + 1) * Qbelow - m * Qalone
    check('alone: gain', gain == 9 * m * m - 9 * m + 1 and gain.subs('m', 1 + s).certified_positive())
    return done


# ---------------------------------------------------------------- the case analysis of Lemma 7

def next_blocks(b, L, H, cmax):
    """the next blocks (d, c) allowed by conditions (i)-(iv) of Lemma 5 after the block of bid b
    with values L..H-1; d runs over all values with e >= 1 and c over 1..cmax"""
    Qb, M = W(L, H, 3), H - 1 - b
    ok = []
    for d in range(1, M + 1):                          # e = H - b - d >= 1
        e = H - b - d
        for c in range(1, cmax + 1):
            Qn = 3 * H * H + 3 * H * c + c * c
            if d == 1 and M * Qb < (M - 1) * Qn:                               # (i)
                continue
            if e * Qn < (e + d) * Qb:                                          # (ii)
                continue
            if d >= 2 and e * c * (3 * H + c) < 3 * (d - 1) * H * H:          # (iii)
                continue
            if (e + c - 1) * c * (3 * H + 2 * c) > 3 * (H + c) ** 2:           # (iv)
                continue
            ok.append((d, c))
    return ok


def main():
    t0 = time.time()
    out = {}
    print('1. Win probabilities: the tie rule against the closed form')
    for n in range(2, 8):
        for S in range(1, 13):
            for H in range(0, S + 1):
                for L in range(0, H + 1):
                    if L == H == 0:
                        continue
                    assert win_tiesum(L, H, S, n) == F(W(L, H, n), n * S ** (n - 1)), (n, S, L, H)
    for S in range(1, 13):
        for H in range(1, S + 1):
            for L in range(0, H + 1):
                assert win_tiesum(L, H, S, 3) == F(L * L + L * H + H * H, 3 * S * S)
    print('   agree for 2 <= n <= 7 and S <= 12')

    print('2. Weakly dominated bids (Proposition 3)')
    XD = 10
    for x in range(0, XD + 1):
        for v in range(x + 1):
            expect = [0] if v <= 1 else list(range(1, v))
            assert undominated(v, x) == expect, (x, v)
            for b in expect:                          # a best reply to a belief of full support
                assert unique_reply(v, b, max(b - 1, 0), x), (x, v, b)
    out['dom_xmax'] = XD
    print(f'   x <= {XD}: the undominated bids are those of Proposition 3')

    print('3. Every bidding function (any map from values to bids), three bidders')
    XALL = 6
    nfun = 0
    for x in range(0, XALL + 1):
        eqs = []
        for beta in product(range(x + 1), repeat=x + 1):
            nfun += 1
            if is_eq_tiesum(beta, x):
                eqs.append(beta)
        assert eqs == theorem(x), (x, eqs)
    out['all_xmax'], out['all_count'] = XALL, nfun
    print(f'   x <= {XALL}: {nfun} functions; the equilibria are those of Theorem 2')

    print('4. Every nondecreasing function with beta(0) = 0, beta(v) <= v - 1, three bidders')
    XMON = 12
    nmon = 0
    for x in range(0, XMON + 1):
        cands = monotone(x)
        nmon += len(cands)
        eqs = [beta for beta in cands if is_eq_tiesum(beta, x)]
        assert eqs == theorem(x), (x, eqs)
    out['mon_xmax'], out['mon_count'] = XMON, nmon
    print(f'   x <= {XMON}: {nmon} functions; the equilibria are those of Theorem 2')

    print('5. Block-by-block search')
    XB3 = 60
    three = []
    for x in range(0, XB3 + 1):
        found = sorted(block_search(x, 3))
        assert found == theorem(x), x
        three.append(len(found))
    out['block3_xmax'], out['three'] = XB3, three
    print(f'   three bidders, x <= {XB3}: the equilibria are those of Theorem 2')
    XBN = 40
    other = {}
    for n in (2, 4, 5, 6, 7):
        other[n] = [len(block_search(x, n)) for x in range(0, XBN + 1)]
        print(f'   n = {n}: numbers of symmetric equilibria for x = 0..{XBN}: {other[n]}')
    out['other'], out['other_xmax'] = {str(n): r for n, r in other.items()}, XBN

    print('6. The candidate floor(2v/3) is a strict equilibrium when 3 does not divide x')
    XF = 400
    for x in range(1, XF + 1):
        beta = tuple(2 * v // 3 for v in range(x + 1))
        if x % 3:
            assert strict_equilibrium(beta, x), x
        else:
            assert not strict_equilibrium(beta, x) and not is_eq_tiesum(beta, x), x
    assert is_eq_tiesum((0, 0, 1, 1), 3) and strict_equilibrium((0, 0, 1, 1), 3)
    L, H = counts((0, 0, 1, 1), 4)
    table = [[(v - b) * W(L[b], H[b], 3) for b in range(4)] for v in range(4)]
    assert table == [[0, -28, -96, -144], [4, 0, -48, -96], [8, 28, 0, -48], [12, 56, 48, 0]]
    out['floor_xmax'] = XF
    print(f'   checked for x <= {XF}; for multiples of 3 it is not an equilibrium; (0,0,1,1) for x = 3')

    print('7. Symbolic identities and positivity certificates')
    names = symbolic_checks()
    out['symbolic'] = len(names)
    print(f'   {len(names)} checks passed')

    print('8. The case analysis of Lemma 7, numerically')
    K, CMAX = 300, 60
    for kk in range(0, K + 1):
        assert next_blocks(2 * kk + 1, 3 * kk + 2, 3 * kk + 3, CMAX) == [(1, 2)], kk
        if kk >= 1:
            assert next_blocks(2 * kk, 3 * kk, 3 * kk + 2, CMAX) == [(1, 1)], kk
    assert next_blocks(0, 0, 2, CMAX) == [(1, 1), (1, 2)]
    assert next_blocks(1, 2, 4, CMAX) == []
    out['lemma_K'], out['lemma_cmax'] = K, CMAX
    print(f'   k <= {K}, c <= {CMAX}: only the pattern passes; after {{2,3}} at bid 1 nothing does')

    out['seconds'] = round(time.time() - t0)
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fpa3.json')
    with open(path, 'w') as f:
        json.dump(out, f, indent=1)
    print(f'All checks passed in {out["seconds"]} seconds.')


if __name__ == '__main__':
    sys.exit(main())
