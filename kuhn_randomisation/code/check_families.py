"""Exact check of Lemma 9 of the paper: for n = 7, 15 (mod 18), n <= 240, the strategy x(u) is optimal exactly for
u in [1/4, 3/4] ([1/3, 3/4] for n = 7); also checks the values of w used in the proof. Writes check_families.json."""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from families import x_family
from kuhn_beta import params, value_sum, p1_guarantee_sum

def w_at(n, plan, d):
    Kp = sum(plan[c][1] for c in range(d + 1, n + 1)); Km = sum(plan[c][1] for c in range(1, d))
    Fp = sum(plan[c][2] for c in range(d + 1, n + 1))
    return (Kp - Km) - 2 * Fp

out = {}
for r in (7, 15):
    ns = list(range(r, 241, 18)); bad = []
    for n in ns:
        V = value_sum(n, 1); lo = Fr(1, 3) if n == 7 else Fr(1, 4); hi = Fr(3, 4)
        for u in (lo, Fr(1, 2), Fr(2, 3), hi):
            if p1_guarantee_sum(n, 1, x_family(n, u)) != V: bad.append((n, str(u), 'not optimal'))
        for u in (lo - Fr(1, 100), hi + Fr(1, 100)):
            if p1_guarantee_sum(n, 1, x_family(n, u)) == V: bad.append((n, str(u), 'optimal outside'))
        P = params(n, 1); d1, d2 = P['d1'], P['d2']
        for u in (Fr(1, 5), Fr(1, 2), Fr(4, 5)):
            plan = x_family(n, u)
            want = (0 if r == 15 else 2, 3 - 4 * u, (1 - 4 * u) if n != 7 else (1 - 3 * u))
            got = (w_at(n, plan, d1), w_at(n, plan, d2), w_at(n, plan, d2 + 1))
            if got != want: bad.append((n, str(u), 'w', [str(x) for x in got]))
    out[str(r)] = dict(n_max=max(ns), count=len(ns), failures=bad)
    print(r, len(ns), 'decks; failures:', bad)
json.dump(out, open('check_families.json', 'w'), indent=1)
