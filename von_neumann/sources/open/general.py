"""Von Neumann's poker with alternating raises and arbitrary stakes 1 = s_0 < s_1 < ... < s_K:
P1 checks (showdown for s_0) or bets (level 1); the responder at level l folds (losing s_{l-1}), calls
(showdown for s_l) or raises to level l+1 (l < K). Closed-form equilibrium and exact verification."""
from fractions import Fraction as Fr

def solution(s):
    K = len(s) - 1
    d = [None] + [s[l] - s[l-1] for l in range(1, K+1)]
    sg = [None] + [s[l-1] + s[l] for l in range(1, K+1)]
    a = [None] + [s[l]**2 * d[l+1] / (d[l] * sg[l+1]**2) for l in range(1, K)]
    g = [None]*(K+1); g[K] = Fr(0)
    for l in range(K-1, 0, -1): g[l] = a[l] / (1 + g[l+1])
    V = [None]*(K+2); V[1] = sg[1] / (sg[1]**2 * (1 + g[1]) + d[1]); V[K+1] = Fr(0)
    for l in range(1, K): V[l+1] = g[l] * d[l] * sg[l+1] / (s[l] * d[l+1]) * V[l]
    be = [None] + [d[l]*V[l]/sg[l] for l in range(1, K+1)] + [Fr(0)]
    t = [None] + [1 - V[l] for l in range(1, K+1)] + [Fr(1)]
    M = [None] + [2*s[l]*V[l]/sg[l] for l in range(1, K+1)]
    F = [None]*(K+1); F[1] = (d[1] + 2*be[1]) / sg[1]
    for l in range(2, K+1): F[l] = M[l-1] * (d[l] + d[l-1]) / sg[l]
    c = [None]*(K+1); c[1] = F[1] + be[2]
    for l in range(2, K+1): c[l] = t[l-1] - be[l-1] + F[l] + be[l+1]
    return dict(K=K, d=d, sg=sg, g=g, V=V, be=be, t=t, c=c, F=F, value=be[1])

def strategies(sol):
    """Interval lists (lo, hi, plan). P1 plan: ('C',) or ('B', j, end) = bet, re-raise j times, then end in {F,K,-};
    P2 plan: ('F',), ('K',) or ('R', j, end) = raise j>=1 times, then end."""
    K, t, c, be = sol['K'], sol['t'], sol['c'], sol['be']
    def end(level_next):   # whether the player still faces a possible raise after his last raise
        return '-' if level_next > K else None
    # P1: decisions at levels 0,2,4,...; his raises reach levels 1,3,5,...
    P1 = [(Fr(0), be[1], ('B', 0, 'F' if 2 <= K else '-')), (be[1], t[1], ('C',))]
    # value bettors [t1,1]: at level 2 (if K>=2): fold [t1, c2-be3), bluff re-raise [c2-be3, c2), call [c2,t3), raise [t3,1] ...
    def chain(lo_val, first_resp_level, player):
        """Plans for hands in [lo_val,1] of a player who made a value bet at level first_resp_level-1."""
        out = []; l = first_resp_level; j = 0 if player == 1 else 1; lo = lo_val
        while True:
            if l > K:                       # no further raise possible
                out.append((lo, Fr(1), (('B', j, '-') if player == 1 else ('R', j, '-')))); break
            # responder at level l with hands [lo, 1]
            fold_hi = c[l] - be[l+1]
            tag = (lambda e, jj=j: ('B', jj, e)) if player == 1 else (lambda e, jj=j: ('R', jj, e))
            out.append((lo, fold_hi, tag('F')))
            if be[l+1] > 0:                 # bluff raise to level l+1, then fold (or nothing if l+1 = K)
                out.append((fold_hi, c[l], (('B', j+1, 'F' if l+2 <= K else '-') if player == 1 else ('R', j+1, 'F' if l+2 <= K else '-'))))
            out.append((c[l], t[l+1], tag('K')))
            lo = t[l+1]; j += 1; l += 2
            if lo >= 1: break
        return out
    P1 += chain(t[1], 2, 1) if K >= 2 else [(t[1], Fr(1), ('B', 0, '-'))]
    # P2 at level 1
    P2 = [(Fr(0), c[1] - be[2], ('F',))]
    if K >= 2:
        P2.append((c[1] - be[2], c[1], ('R', 1, 'F' if 3 <= K else '-')))
        P2.append((c[1], t[2], ('K',)))
        P2 += chain(t[2], 3, 2)
    else:
        P2.append((c[1], Fr(1), ('K',)))
    P1 = [p for p in P1 if p[1] > p[0]]; P2 = [p for p in P2 if p[1] > p[0]]
    return P1, P2

def all_plans(K):
    P1 = [('C',)]; P2 = [('F',), ('K',)]
    for j in range(0, K+1):
        if 2*j+1 > K: break
        P1 += [('B', j, 'F'), ('B', j, 'K')] if 2*j+2 <= K else [('B', j, '-')]
    for j in range(1, K+1):
        if 2*j > K: break
        P2 += [('R', j, 'F'), ('R', j, 'K')] if 2*j+1 <= K else [('R', j, '-')]
    return P1, P2

def outcome(p1, p2, s):
    """('show', stake) -> stake*sign(x-y);  ('fix', amount) -> amount to P1."""
    K = len(s) - 1
    if p1[0] == 'C': return ('show', s[0])
    if p2[0] == 'F': return ('fix', s[0])
    if p2[0] == 'K': return ('show', s[1])
    r1, r2 = p1[1], p2[1]; level = 1; actor = 2
    while True:
        if actor == 2:
            if r2 > 0 and level < K: r2 -= 1; level += 1; actor = 1; continue
            return ('fix', s[level-1]) if p2[2] == 'F' else ('show', s[level])
        else:
            if r1 > 0 and level < K: r1 -= 1; level += 1; actor = 2; continue
            return ('fix', -s[level-1]) if p1[2] == 'F' else ('show', s[level])

def payoff_vs(z, plan, opp, s, me):
    """Exact expected payoff to `me` (1 or 2) holding z and playing plan, against opponent interval strategy."""
    tot = Fr(0)
    for lo, hi, q in opp:
        kind, amt = outcome(plan, q, s) if me == 1 else outcome(q, plan, s)
        if kind == 'fix': tot += (amt if me == 1 else -amt)*(hi - lo)
        else:
            below = max(Fr(0), min(hi, z) - lo); above = max(Fr(0), hi - max(lo, z))
            tot += amt*(below - above)          # me wins against lower opponent hands
    return tot

def verify(s, tol=0):
    sol = solution(s); K = sol['K']
    P1, P2 = strategies(sol)
    # coverage
    for strat in (P1, P2):
        assert strat[0][0] == 0 and strat[-1][1] == 1 and all(strat[i][1] == strat[i+1][0] for i in range(len(strat)-1)), strat
    A1, A2 = all_plans(K)
    for me, mine, opp, plans in ((1, P1, P2, A1), (2, P2, P1, A2)):
        pts = set()
        for lo, hi, _ in mine + opp: pts |= {lo, hi}
        pts = sorted(pts); test = set(pts)
        for i in range(len(pts)-1): test.add((pts[i] + pts[i+1])/2)
        for z in sorted(test):
            best = max(payoff_vs(z, p, opp, s, me) for p in plans)
            # prescribed plans at z (both neighbouring intervals at a breakpoint)
            pres = [q for lo, hi, q in mine if lo <= z <= hi]
            for q in pres:
                if payoff_vs(z, q, opp, s, me) < best - tol:
                    return False, (me, z, q, payoff_vs(z, q, opp, s, me), best), sol
    # value: integrate P1's payoff over x against P2 (piecewise linear: Simpson exact on each piece)
    pts = sorted({p for lo, hi, _ in P1 + P2 for p in (lo, hi)})
    val = Fr(0)
    for i in range(len(pts)-1):
        a, b = pts[i], pts[i+1]; m = (a+b)/2
        q = [pl for lo, hi, pl in P1 if lo <= m < hi][0]
        fa, fm, fb = (payoff_vs(z, q, P2, s, 1) for z in (a, m, b))
        val += (b - a)*(fa + 4*fm + fb)/6
    return val == sol['value'], val, sol

if __name__ == "__main__":
    import random
    random.seed(5)
    ok = 0
    tests = []
    for K in range(1, 8):
        tests.append([Fr(1) + l*Fr(2) for l in range(K+1)])                 # limit, B = 2
        tests.append([Fr(1) + l*Fr(1, 3) for l in range(K+1)])              # limit, B = 1/3
        tests.append([Fr(3)**l for l in range(K+1)])                         # pot limit
        for _ in range(6):
            st = [Fr(1)]
            for l in range(K): st.append(st[-1] + Fr(random.randint(1, 60), random.randint(1, 12)))
            tests.append(st)
    for st in tests:
        good, val, sol = verify(st)
        if good: ok += 1
        else: print("FAIL", [str(x) for x in st], val)
    print("verified", ok, "of", len(tests))
