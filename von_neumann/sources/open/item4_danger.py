"""Dangerous same-index pairs for the transfer without replacement (Theorem 6 profile)."""
from fractions import Fraction as Fr
from general import solution, strategies, all_plans, outcome
import sys
def phi_sigma(p1, p2, s, me):
    kind, amt = outcome(p1, p2, s)
    if kind == 'fix': return (amt if me == 1 else -amt), 0
    return 0, amt
def regions(sol):
    P1, P2 = strategies(sol)
    pts = sorted({x for lo, hi, _ in P1 + P2 for x in (lo, hi)})
    out = []
    for a, b in zip(pts, pts[1:]):
        m = (a+b)/2
        p1 = [p for lo, hi, p in P1 if lo <= m < hi][0]; p2 = [p for lo, hi, p in P2 if lo <= m < hi][0]
        out.append((a, b, p1, p2))
    return out
st = [Fr(x) for x in sys.argv[1].split(',')]
sol = solution(st); K = sol['K']; A1, A2 = all_plans(K)
for a, b, p1, p2 in regions(sol):
    for me, mine, opp, alts in ((1, p1, p2, A1), (2, p2, p1, A2)):
        for p in alts:
            if p == mine: continue
            if me == 1: f0, s0 = phi_sigma(mine, opp, st, 1); f1, s1 = phi_sigma(p, opp, st, 1)
            else: f0, s0 = phi_sigma(opp, mine, st, 2); f1, s1 = phi_sigma(opp, p, st, 2)
            if f0 - f1 > abs(s0 - s1):
                print(f"[{float(a):.3f},{float(b):.3f}) P{me} plays {mine} vs {opp}; alt {p}: phi*-phi={f0-f1} > |sig*-sig|={abs(s0-s1)}")
