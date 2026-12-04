"""Finite decks: cards 0..n-1 dealt without replacement. Transfer the continuous equilibrium of general.py:
cut points times n (and, for n = nu+1, shifted as in Corollary 9(a) of the distributions paper)."""
from fractions import Fraction as Fr
from math import lcm
from general import solution, all_plans, outcome

def cuts(sol):
    K = sol['K']; pts = {'b1': sol['be'][1]}
    for l in range(1, K+1):
        pts[f't{l}'] = sol['t'][l]; pts[f'c{l}'] = sol['c'][l]
        if l+1 <= K: pts[f'cb{l}'] = sol['c'][l] - sol['be'][l+1]
    return pts

def card_strategies(sol, n, shift):
    """Integer cut points: x*n for the first cut (bluff count) and x*n + shift for the others."""
    K = sol['K']; t, c, be = sol['t'], sol['c'], sol['be']
    def I(v, first=False):
        w = v*n + (0 if first else shift)
        assert w.denominator == 1, (v, n); return int(w)
    P1 = []; P2 = []
    def put(strat, lo, hi, plan):
        for k in range(lo, hi): strat.append(plan)
    # P1
    put(P1, 0, I(be[1], True), ('B', 0, 'F' if 2 <= K else '-'))
    put(P1, I(be[1], True), I(t[1]), ('C',))
    def chain(strat, lo, first_level, player):
        l = first_level; j = 0 if player == 1 else 1
        while True:
            if l > K:
                put(strat, lo, n, ('B', j, '-') if player == 1 else ('R', j, '-')); return
            fh = I(c[l] - be[l+1]) if l+1 <= K else I(c[l])
            tag = (lambda e, jj=j: ('B', jj, e)) if player == 1 else (lambda e, jj=j: ('R', jj, e))
            put(strat, lo, fh, tag('F'))
            if l+1 <= K:
                bl = ('B', j+1, 'F' if l+2 <= K else '-') if player == 1 else ('R', j+1, 'F' if l+2 <= K else '-')
                put(strat, fh, I(c[l]), bl)
            hi = I(t[l+1]) if l+1 <= K else n
            put(strat, I(c[l]), hi, tag('K'))
            if l+1 > K: return
            lo = hi; j += 1; l += 2
    if K >= 2: chain(P1, I(t[1]), 2, 1)
    else: put(P1, I(t[1]), n, ('B', 0, '-'))
    put(P2, 0, I(c[1] - be[2]) if K >= 2 else I(c[1]), ('F',))
    if K >= 2:
        put(P2, I(c[1] - be[2]), I(c[1]), ('R', 1, 'F' if 3 <= K else '-'))
        put(P2, I(c[1]), I(t[2]), ('K',))
        chain(P2, I(t[2]), 3, 2)
    else: put(P2, I(c[1]), n, ('K',))
    assert len(P1) == n and len(P2) == n, (len(P1), len(P2), n)
    return P1, P2

def check_equilibrium(s, P1, P2):
    n = len(P1); K = len(s) - 1; A1, A2 = all_plans(K)
    def pay(me, z, plan, opp):
        tot = 0
        for w in range(n):
            if w == z: continue
            q = opp[w]
            kind, amt = outcome(plan, q, s) if me == 1 else outcome(q, plan, s)
            if kind == 'fix': tot += amt if me == 1 else -amt
            else: tot += amt if z > w else -amt
        return tot
    for me, mine, opp, plans in ((1, P1, P2, A1), (2, P2, P1, A2)):
        for z in range(n):
            vals = {p: pay(me, z, p, opp) for p in plans}
            if vals[mine[z]] < max(vals.values()): return False, (me, z, mine[z], vals[mine[z]], max(vals.values()))
    total = sum(pay(1, z, P1[z], P2) for z in range(n))
    return True, total

if __name__ == "__main__":
    import sys
    for st in ([Fr(1), Fr(3), Fr(5)], [Fr(1), Fr(3), Fr(5), Fr(7)], [Fr(1), Fr(2), Fr(3), Fr(4)], [Fr(1), Fr(3), Fr(9), Fr(27)]):
        sol = solution(st); pts = cuts(sol)
        N = lcm(*[v.denominator for v in pts.values()])
        print("stakes", [str(x) for x in st], "N =", N, " value", sol['value'])
        for r in (1, 2):
            for shift, n in ((0, r*N), (1, r*N + 1)):
                if n > 4000: continue
                if shift == 0:
                    P1, P2 = card_strategies(sol, r*N, 0)
                else:
                    # n = nu+1: bluff count nu*b1, other cut points nu*x + 1
                    P1, P2 = card_strategies(sol, r*N, 1)
                    P1 = P1 + [P1[-1]]; P2 = P2 + [P2[-1]]   # extend the top block by one card
                ok, info = check_equilibrium(st, P1, P2)
                nn = len(P1)
                print(f"   n={nn}: equilibrium={ok}", info if not ok else f"total={info}, n(n-1)V={nn*(nn-1)*sol['value']}")
