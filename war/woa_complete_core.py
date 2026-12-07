"""Core functions of the finite war of attrition: the payoff and the closed form of Theorem 3."""
import math
from fractions import Fraction as F

def u(V, a, t, s):
    return V - s if t > s else (-t if t < s else a * V - t)

def payoffs_against(V, a, x, q):
    """U(t) for t = 0..x against the mixed strategy q (list of x+1 fractions)."""
    return [sum(q[s] * u(V, a, t, s) for s in range(x + 1) if q[s]) for t in range(x + 1)]

def closed_form(V, a, x):
    """Theorem 3: the symmetric equilibrium (list of x+1 fractions), its support and its payoff."""
    if a * V >= x:
        p = [F(0)] * (x + 1); p[x] = F(1)
        return p, [x], a * V - x
    k = math.floor(a * V); f = a * V - k; m = x - 1 - k
    r = [None] * (m + 1)
    r[m] = (1 - a) * V / ((1 - a) * V + 1 - f)
    for t in range(m - 1, -1, -1):
        r[t] = (1 - a) * V / ((1 - 2 * a) * V + 1 + a * V * r[t + 1])
    p = [F(0)] * (x + 1); T = F(1)
    for t in range(m + 1):
        p[t] = T * (1 - r[t]); T *= r[t]
    p[x] += T
    supp = list(range(m + 1)) + ([x] if m < x else [])
    return p, sorted(set(supp)), a * V * (1 - r[0])

