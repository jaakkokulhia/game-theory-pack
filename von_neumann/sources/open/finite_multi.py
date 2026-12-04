"""Finite deck 0..n-1 without replacement: interval strategies with integer cut points; exact best-reply check
for every card and plan (segment sums, integer arithmetic)."""
from multi import plans_size, outcome

def card_payoff(k, me, plan, size, opp_segs, S):
    """Total payoff to `me` (1 or 2) with card k. For P1, plan ('C',) or (i, j, t) and opp_segs = P2 segments per size;
    for P2, plan q at bet size `size` and opp_segs = P1 segments."""
    tot = 0
    def cnt(lo, hi):          # (#cards below k) - (#cards above k) in [lo,hi), own card excluded
        below = max(0, min(hi, k) - lo); above = max(0, hi - max(lo, k+1))
        return below - above
    def num(lo, hi): return hi - lo - (1 if lo <= k < hi else 0)
    if me == 1:
        if plan[0] == 'C':
            n = opp_segs[0][-1][1]
            return cnt(0, n)                         # showdown for 1 against every card
        i = plan[0]
        for lo, hi, q in opp_segs[i]:
            kind, amt = outcome(plan[1:], q, S[i])
            tot += amt*num(lo, hi) if kind == 'fix' else amt*cnt(lo, hi)
        return tot
    for lo, hi, p in opp_segs:
        if p[0] != size: continue
        kind, amt = outcome(p[1:], plan, S[size])
        tot += -amt*num(lo, hi) if kind == 'fix' else amt*cnt(lo, hi)
    return tot

def check(P1, P2s, S):
    n = P1[-1][1]; sizes = len(S)
    A1 = [('C',)] + [(i,) + p for i in range(sizes) for p in plans_size(len(S[i])-1)[0]]
    plan1 = {}
    for lo, hi, p in P1:
        for k in range(lo, hi): plan1[k] = p
    for k in range(n):
        vals = {p: card_payoff(k, 1, p, None, P2s, S) for p in A1}
        if vals[plan1[k]] < max(vals.values()): return False, ('P1', k, plan1[k], vals[plan1[k]], max(vals.values()))
    for i in range(sizes):
        A2 = plans_size(len(S[i])-1)[1]; plan2 = {}
        for lo, hi, q in P2s[i]:
            for k in range(lo, hi): plan2[k] = q
        for k in range(n):
            vals = {q: card_payoff(k, 2, q, i, P1, S) for q in A2}
            if vals[plan2[k]] < max(vals.values()): return False, ('P2', i, k, plan2[k], vals[plan2[k]], max(vals.values()))
    total = sum(card_payoff(k, 1, plan1[k], None, P2s, S) for k in range(n))
    return True, total
