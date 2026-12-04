"""Check GMvN (3.7.4), (4.2.4) and (3.8.1) with our own Part II solver."""
from fractions import Fraction as Fr
from itertools import permutations
from part2 import solve_order
import random
random.seed(3)
bad = 0; cases = 0
for trial in range(40):
    m = random.randint(3, 5)
    a = sorted({Fr(random.randint(10, 60)) for _ in range(m)}, reverse=True)
    if len(a) < 3: continue
    sols = [(o, z, h) for o in permutations(range(1, len(a))) for ok, z, h in [solve_order(a, o)] if ok]
    if len(sols) != 1: print("orders found:", len(sols), a); bad += 1; continue
    order, z, h = sols[0]
    # theta_i = overall frequency of bid i
    k = len(order); zs = [Fr(0)] + [z[j] for j in order] + [Fr(1)]
    theta = [Fr(0)]*len(a)
    for q in range(k+1):
        act = [0] + list(order[q:]); L = zs[q+1] - zs[q]
        for i in act: theta[i] += h[q]/a[i]*L
    for nu in range(1, len(a)):
        prod = Fr(1)
        for lam in range(nu, len(a)): prod *= 2*a[lam]/(a[lam-1] + a[lam])
        if sum(theta[:nu]) != prod: bad += 1
        if a[nu]*theta[nu] != (a[nu-1] - a[nu])*sum(theta[:nu])/2: bad += 1
    # ordering of thresholds vs a_nu theta_nu
    idx = list(range(1, len(a)))
    if sorted(idx, key=lambda j: z[j]) != sorted(idx, key=lambda j: a[j]*theta[j]): bad += 1
    cases += 1
assert bad == 0
import json; json.dump(dict(systems=cases), open("data/part44.json", "w"))
print("bid systems", cases, "disagreements", bad)
