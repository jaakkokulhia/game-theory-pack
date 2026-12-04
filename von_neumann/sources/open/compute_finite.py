"""Finite decks dealt without replacement: the continuous cut points scaled by n. data/finite.json."""
import json
from fractions import Fraction as Fr
from math import lcm
from general import solution
from finite_check import cuts, card_strategies, check_equilibrium
res = []
for st in ([1, 3, 5], [1, 3, 9, 27], [1, 3, 5, 7]):
    st = [Fr(x) for x in st]; sol = solution(st)
    N = lcm(*[v.denominator for v in cuts(sol).values()])
    for r in ((1, 2) if N < 1000 else (1,)):
        for shift in (0, 1):
            P1, P2 = card_strategies(sol, r*N, shift)
            if shift: P1 = P1 + [P1[-1]]; P2 = P2 + [P2[-1]]
            ok, total = check_equilibrium(st, P1, P2); n = len(P1)
            assert ok and total == n*(n-1)*sol['value']
            res.append(dict(stakes=[str(x) for x in st], N=N, n=n, total=str(total)))
            print(res[-1], flush=True)
json.dump(res, open('data/finite.json', 'w'), indent=1)
