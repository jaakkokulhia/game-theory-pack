"""Check Proposition (all good strategies of the second player, Section 19.15) on step functions, exactly."""
from fractions import Fraction as Fr
import random
random.seed(7)
def H(x, steps, a, b):
    """gain of a high bid over a low bid with hand x against sigma given as [(lo, hi, value)]"""
    tot = Fr(0)
    for lo, hi, s in steps:
        below = max(Fr(0), min(hi, x) - lo); above = max(Fr(0), hi - max(lo, x))
        tot += (a*s - b)*(below - above) + b*(1 - s)*(hi - lo)
    return tot
ok = bad = 0
for trial in range(300):
    a, b = Fr(random.randint(2, 9)), Fr(1)
    u = (a-b)*b/(a*(a+3*b)); v = (a*a + 2*a*b - b*b)/(a*(a+3*b))
    k = random.randint(1, 6); cuts = sorted({u + (v-u)*Fr(random.randint(1, 99), 100) for _ in range(k)})
    pts = [u] + cuts + [v]; vals = [Fr(random.randint(0, 10), 10) for _ in range(len(pts)-1)]
    # rescale to make the average over [u,v] exactly b/a where possible
    tot = sum(vv*(pts[i+1]-pts[i]) for i, vv in enumerate(vals))
    if tot == 0: continue
    vals = [min(Fr(1), vv*(b/a)*(v-u)/tot) for vv in vals]
    steps = [(Fr(0), u, Fr(0))] + [(pts[i], pts[i+1], vals[i]) for i in range(len(vals))] + [(v, Fr(1), Fr(1))]
    integ = lambda z: sum(s*max(Fr(0), hi - max(lo, z)) for lo, hi, s in steps if lo < v and hi > z and hi <= v)
    cond = integ(u) == (b/a)*(v-u) and all(integ(z) >= (b/a)*(v-z) for z in pts)
    # rho best reply: H >= 0 outside [u,v], <= 0 inside (check at breakpoints and midpoints; H piecewise linear)
    test = sorted(set(pts + [Fr(0), Fr(1)] + [(p+q)/2 for p, q in zip(pts, pts[1:])] + [u/2, (v+1)/2]))
    best = all((H(x, steps, a, b) <= 0) if u <= x <= v else (H(x, steps, a, b) >= 0) for x in test)
    if cond == best: ok += 1
    else: bad += 1
print("agree", ok, "disagree", bad)
