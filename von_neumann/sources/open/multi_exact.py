"""Exact verification of interval strategies in the alternating game with several bet sizes and raises."""
from fractions import Fraction as Fr
from multi import plans_size, outcome

def plan_payoff_p1(x, p, P2s, S):
    """P1 at hand x playing p ('C',) or (i, j, t), against P2's interval strategies (one list per size)."""
    if p[0] == 'C':
        return 2*x - 1                                          # showdown for 1 against all hands
    i = p[0]; tot = Fr(0)
    for lo, hi, q in P2s[i]:
        kind, amt = outcome(p[1:], q, S[i])
        if kind == 'fix': tot += amt*(hi - lo)
        else: tot += amt*(max(Fr(0), min(hi, x) - lo) - max(Fr(0), hi - max(lo, x)))
    return tot

def plan_payoff_p2(y, i, q, P1, S):
    """P2 at hand y facing a bet of size i and playing q, integrated over P1's hands that bet size i."""
    tot = Fr(0)
    for lo, hi, p in P1:
        if p[0] != i: continue
        kind, amt = outcome(p[1:], q, S[i])
        if kind == 'fix': tot -= amt*(hi - lo)
        else: tot += amt*(max(Fr(0), min(hi, y) - lo) - max(Fr(0), hi - max(lo, y)))
    return tot

def verify(P1, P2s, S):
    sizes = len(S)
    P1plans = [('C',)] + [(i,) + p for i in range(sizes) for p in plans_size(len(S[i])-1)[0]]
    pts = set()
    for lo, hi, _ in P1: pts |= {lo, hi}
    for st in P2s:
        for lo, hi, _ in st: pts |= {lo, hi}
    pts = sorted(pts); test = set(pts) | {(pts[k]+pts[k+1])/2 for k in range(len(pts)-1)}
    for z in sorted(test):
        best = max(plan_payoff_p1(z, p, P2s, S) for p in P1plans)
        for lo, hi, p in P1:
            if lo <= z <= hi and plan_payoff_p1(z, p, P2s, S) != best:
                return False, ('P1', z, p, plan_payoff_p1(z, p, P2s, S), best)
        for i in range(sizes):
            Q = plans_size(len(S[i])-1)[1]
            best = max(plan_payoff_p2(z, i, q, P1, S) for q in Q)
            for lo, hi, q in P2s[i]:
                if lo <= z <= hi and plan_payoff_p2(z, i, q, P1, S) != best:
                    return False, ('P2', i, z, q, plan_payoff_p2(z, i, q, P1, S), best)
    val = Fr(0)
    for k in range(len(pts)-1):
        a, b = pts[k], pts[k+1]; m = (a+b)/2
        p = [pl for lo, hi, pl in P1 if lo <= m < hi][0]
        fa, fm, fb = (plan_payoff_p1(z, p, P2s, S) for z in (a, m, b))
        val += (b - a)*(fa + 4*fm + fb)/6
    return True, val
