"""One-parameter families x(u) for n = 18m+7 and n = 18m+15: four cards randomise, each with the
same probability u (a low card bluffs, a middle card calls, three high cards value-bet).
x(u) is affine in u, so if x(1/4) and x(3/4) are optimal, so is every x(u) in between."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from blocks import Vstar, y_block

def x_family(n, u):
    m, r = divmod(n, 18)
    assert r in (7, 15)
    B, CC, CF = (Fr(1), Fr(0), Fr(0)), (Fr(0), Fr(1), Fr(0)), (Fr(0), Fr(0), Fr(1))
    bluff = (u, Fr(0), 1 - u); call = (Fr(0), u, 1 - u); value = (u, 1 - u, Fr(0))
    plan = {}
    if r == 15:
        spec = [(1, 2*m+1, B), (2*m+2, 2*m+2, bluff), (2*m+3, 6*m+5, CF), (6*m+6, 6*m+6, call),
                (6*m+7, 12*m+9, CC), (12*m+10, 12*m+12, value), (12*m+13, n, B)]
    else:
        spec = [(1, 2*m, B), (2*m+1, 2*m+1, bluff), (2*m+2, 6*m+2, CF), (6*m+3, 6*m+3, call),
                (6*m+4, 12*m+4, CC), (12*m+5, 12*m+7, value), (12*m+8, n, B)]
    for lo, hi, p in spec:
        for c in range(lo, hi + 1): plan[c] = p
    assert sorted(plan) == list(range(1, n + 1))
    return plan

if __name__ == '__main__':
    from kuhn import p1_guarantee_sum
    for r in (7, 15):
        ok_all, out_all = True, True
        for n in range(r, 241, 18):
            vs = Vstar(n) * n * (n - 1)
            res = {u: p1_guarantee_sum(n, x_family(n, u)) == vs
                   for u in (Fr(1,4), Fr(1,3), Fr(1,2), Fr(2,3), Fr(3,4))}
            outside = {u: p1_guarantee_sum(n, x_family(n, u)) == vs for u in (Fr(1,4) - Fr(1,100), Fr(3,4) + Fr(1,100))}
            if not all(res.values()):
                ok_all = False; print(f"  n={n}: inside failures {[(str(u), v) for u, v in res.items() if not v]}")
            if any(outside.values()):
                out_all = False; print(f"  n={n}: optimal outside [1/4,3/4]: {[(str(u)) for u, v in outside.items() if v]}")
        print(f"r={r}: x(u) optimal for u in {{1/4,1/3,1/2,2/3,3/4}} for all n<=240: {ok_all}; "
              f"not optimal just outside: {out_all}")
