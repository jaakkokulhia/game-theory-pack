"""Continuous solution of Part II (m bids, no seeing) for a given order of the thresholds, and its discretisation."""
from fractions import Fraction as Fr
from itertools import permutations
from math import lcm
from simbids import is_good
import sys

from ratfun import solve_linear

def solve_order(a, order):
    """order: bids j>=2 listed by increasing threshold. Unknowns: thresholds z_j. Zones [0,z_o1),[z_o1,z_o2),...,[z_last,1]."""
    m = len(a); k = len(order)
    # zone q (q = 0..k) is below the q-th threshold of `order` (zone k is the top zone [z_last, 1]); active set:
    def active(q): return [0] + [j for j in order[q:]]            # bids still below their threshold
    h = [1/sum(1/Fr(a[i]) for i in active(q)) for q in range(k+1)]
    # unknown vector: zone lengths L_0..L_{k-1} (L_k = 1 - sum)
    def lin_R(i):            # R_i as (coef vector over L, const)
        co = [Fr(0)]*k; c0 = Fr(0)
        for q in range(k+1):
            if i in active(q):
                w = h[q]/a[i]
                if q < k: co[q] += w
                else:
                    c0 += w
                    for p in range(k): co[p] -= w
        return co, c0
    eqs = []
    for idx, j in enumerate(order):
        # zones below z_j: q = 0..idx ; above: q = idx+1..k
        co = [Fr(0)]*k; c0 = Fr(0)
        for q in range(k+1):
            w = h[q]/a[0]*(1 if q > idx else -1)*a[0]          # a_1 * rho_1 * (+1 above, -1 below)
            if q < k: co[q] += w
            else:
                c0 += w
                for p in range(k): co[p] -= w
        # minus [a_j * sum_{i<j} R_i + sum_{1<i<j} a_i R_i]
        for i in range(j):
            ci, k0 = lin_R(i); f = a[j] + (a[i] if i >= 1 else 0)
            co = [x - f*y for x, y in zip(co, ci)]; c0 -= f*k0
        eqs.append((co, -c0))
    L = solve_linear([e[0] for e in eqs], [e[1] for e in eqs])
    z = {}; acc = Fr(0)
    for idx, j in enumerate(order): acc += L[idx]; z[j] = acc
    ok = all(x > 0 for x in L) and acc < 1
    return ok, z, h

def discretise(a, order, z, h, S):
    m = len(a); rho = []
    for s in range(1, S+1):
        y = Fr(2*s - 1, 2*S)                       # midpoint of the hand's cell
        q = sum(1 for j in order if z[j] < y)      # number of thresholds below y
        act = [0] + list(order[q:])
        row = [Fr(0)]*m
        for i in act: row[i] = h[q]/a[i]
        rho.append(tuple(row))
    return rho

if __name__ == "__main__":
    a = [Fr(x) for x in sys.argv[1].split(',')]
    for order in permutations(range(1, len(a))):
        ok, z, h = solve_order(a, order)
        if ok:
            N = lcm(*[v.denominator for v in z.values()])
            print("order", order, {j+1: str(v) for j, v in z.items()}, "N =", N)
            for S in (N, 2*N):
                rho = discretise(a, order, z, h, S)
                print("   S =", S, "discretised Part II strategy good:", is_good(rho, a))
            for S in (N-1, N+1):
                if S > 0: print("   S =", S, "good:", is_good(discretise(a, order, z, h, S), a))
