"""Discrete hands via the transfer principle: (A)+(B), (A)+(C), (A)+(B)+(C). Writes data/transfer.json."""
import json, sys
from fractions import Fraction as Fr
from math import lcm
from part2 import solve_order, discretise
from simbids import is_good, ranges
from itertools import permutations
from boundary_solve import solve as bsolve
from multi_exact import verify as cverify
from finite_multi import check as check_without, card_payoff
from multi import plans_size, outcome

out = {}
# (A)+(B): Part II discretised
ab = []
for a in ([3,2,1], [4,2,1], [5,3,2,1]):
    a = [Fr(x) for x in a]
    for order in permutations(range(1, len(a))):
        ok, z, h = solve_order(a, order)
        if not ok: continue
        N = lcm(*[v.denominator for v in z.values()])
        good = {S: is_good(discretise(a, order, z, h, S), a) for S in (N-1, N, N+1, 2*N)}
        assert good[N] and good[2*N] and not good[N-1] and not good[N+1]
        ab.append(dict(bids=[str(x) for x in a], z={str(j+1): str(v) for j, v in z.items()}, N=N))
out['ab'] = ab
wid = {}
for S, a in ((45, [3,2,1]), (44, [3,2,1]), (46, [3,2,1]), (12, [4,2,1]), (13, [4,2,1]), (24, [4,2,1])):
    lo, hi = ranges(S, [float(x) for x in a])
    wid[f"{S}:{a}"] = dict(width=float((hi-lo).max()), osc=float(max(abs(lo[s,0]-lo[s+1,0]) for s in range(S//3))))
out['widths'] = wid

# (B)+(C): two bet sizes, one raise each
P1 = [(0, 'x1', (0, 0, 'F')), ('x1', 'x2', (1, 0, 'F')), ('x2', 'x3', ('C',)), ('x3', 'x4', (0, 0, 'F')),
      ('x4', 'x5', (0, 0, 'K')), ('x5', 'x6', (1, 0, 'F')), ('x6', 1, (1, 0, 'K'))]
P2 = [[(0, 'd0', ('F',)), ('d0', 'e0', ('R', 1, '-')), ('e0', 'f0', ('K',)), ('f0', 1, ('R', 1, '-'))],
      [(0, 'd1', ('F',)), ('d1', 'e1', ('R', 1, '-')), ('e1', 'f1', ('K',)), ('f1', 1, ('R', 1, '-'))]]
approx = dict(x1=0.026, x2=0.1, x3=0.77, x4=0.79, x5=0.85, x6=0.89, d0=0.4, e0=0.437, f0=0.82, d1=0.55, e1=0.565, f1=0.944)
bc = []
for S in ([[1,2,3],[1,3,5]], [[1,2,3],[1,4,7]], [[1,Fr(3,2),2],[1,3,5]]):
    S = [[Fr(x) for x in s] for s in S]
    ap = dict(approx)
    for it in range(12):
        sol, info = bsolve(P1, P2, S, ap)
        new = {k: float(v) for k, v in sol.items()}
        if sorted(new, key=new.get) == sorted(ap, key=ap.get): break
        ap = {k: 0.5*ap[k] + 0.5*new[k] for k in ap}
    sub = lambda st: [(sol.get(lo, lo) if isinstance(lo, str) else Fr(lo), sol.get(hi, hi) if isinstance(hi, str) else Fr(hi), p) for lo, hi, p in st]
    ok, val = cverify(sub(P1), [sub(P2[0]), sub(P2[1])], S)
    assert ok and val == sol['x2']
    N = lcm(*[v.denominator for v in sol.values()])
    bc.append(dict(stakes=[[str(x) for x in s] for s in S], cuts={k: str(v) for k, v in sol.items()}, value=str(val), N=N))
out['bc'] = bc

# finite decks for the first instance: without replacement (n = N, N+1) and with replacement (S = N)
inst = bc[0]; sol = {k: Fr(v) for k, v in inst['cuts'].items()}; N = inst['N']; Si = [[1,2,3],[1,3,5]]
def scaled(st, n, shift):
    res = []
    for lo, hi, p in st:
        def I(u):
            if not isinstance(u, str): return int(u)*n
            w = sol[u]*n + (0 if (u in ('x1', 'x2') or shift == 0) else 1); assert w.denominator == 1; return int(w)
        res.append([I(lo), I(hi), p])
    if shift: res[-1][1] += 1
    return [tuple(x) for x in res]
fin = []
for shift in (0, 1):
    A = scaled(P1, N, shift); B = [scaled(s, N, shift) for s in P2]
    ok, tot = check_without(A, B, Si); n = A[-1][1]
    assert ok and tot == n*(n-1)*Fr(inst['value'])
    fin.append(dict(n=n, total=tot))
out['bc_finite'] = fin
# with replacement (ties pay nothing): own card counts as a tie
import finite_multi as fm
def card_payoff_with(k, me, plan, size, opp, S):
    tot = card_payoff(k, me, plan, size, opp, S)
    # add the own card's contribution: fixed payments against the opponent's plan for the same card
    if me == 1:
        if plan[0] == 'C': return tot
        i = plan[0]; q = [q for lo, hi, q in opp[i] if lo <= k < hi][0]
        kind, amt = outcome(plan[1:], q, S[i]); return tot + (amt if kind == 'fix' else 0)
    p = [p for lo, hi, p in opp if lo <= k < hi][0]
    if p[0] != size: return tot
    kind, amt = outcome(p[1:], plan, S[size]); return tot + (-amt if kind == 'fix' else 0)
fm.card_payoff = card_payoff_with
A = scaled(P1, N, 0); B = [scaled(s, N, 0) for s in P2]
ok, tot = fm.check(A, B, Si)
assert ok and tot == N*N*Fr(inst['value'])
out['bc_with'] = dict(S=N, total=tot)
json.dump(out, open('data/transfer.json', 'w'), indent=1)
print(json.dumps(out)[:1500])
