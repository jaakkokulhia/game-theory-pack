"""Three players with n cards (the model of Krityakierne, Thanatipanonda and Zeilberger): the theorem and corollary
on equilibria of threshold form.
(1) The continuous thresholds A, B, C and value V_3(b) (Theorem 13 of the Newman paper), to 50 digits.
(2) The conditions of the theorem against a direct check of every card and both actions of each player, by summation
    over all deals (n <= 22) and by counting (23 <= n <= 50), for all threshold profiles near n(A, B, C), with the
    callers' thresholds equal or differing by 1 or 2.
(3) All equilibria of the form of the theorem for n <= NMAX (every threshold of the callers), compared with the list
    of the Newman paper for n <= 150; the first player's payoff; the proportion of deck sizes against vol(R).
(4) Corollary (b): a witness whose deviations lie inside R, and a large deck size obtained from it by a q with
    q(A, B, C) close to whole numbers, checked exactly.
Writes data/three.json."""
import json, time, itertools
from decimal import Decimal as Dd, getcontext
import numpy as np
from three_player import (payoff_tables, check_brute, profile, is_equilibrium, theorem_conditions, scan, scan_asym,
                          first_total)

getcontext().prec = 50
BETS = [1, 2, 3, 4]
NMAX = 2000
ASYM_NMAX = 300
NEWMAN = {1: [26, 28, 38, 57, 61, 63, 65, 73, 98, 100, 133, 135], 2: [29, 54, 57, 82, 110, 121, 149],
          3: [50, 57, 109, 116, 123], 4: [101, 105]}          # Newman paper, restricted search, 9 <= n <= 150


def thresholds(b):
    b = Dd(b)
    A = lambda C: max(Dd(0), ((b + 3)*C*C - b)/3).sqrt()
    B = lambda C: (C + (C*C + 3).sqrt())/3
    F = lambda C: A(C)*(2*b*C + 3*C - b) - b*(1 - B(C))
    lo, hi = (b/(b + 3)).sqrt(), Dd(1)
    for _ in range(200):
        mid = (lo + hi)/2
        lo, hi = (mid, hi) if F(mid) < 0 else (lo, mid)
    C = (lo + hi)/2
    return A(C), B(C), C


def V3(b):
    A, B, C = thresholds(b)
    b = Dd(b)
    return (A*((b + 3)*C*C - b - 1) + B**3 - B - A**3 + A + (b + 1)*(1 - B**3) - b*C*(1 - B*B) - (b + 1)*(1 - B))


def region(b):
    """The limits L1, L2, L3 of the conditions divided by n, as functions of the deviations (a, e, c), their windows,
    and the volume of R."""
    A, B, C = thresholds(b)
    bb = Dd(b)
    L = [lambda a, e, c: 2*(bb + 3)*C*c - 6*A*a + 3*A - 3*(bb + 3)*C + 3*bb,
         lambda a, e, c: (6*B - 2*C)*e - 2*B*c - 3*B + 2*C + 3,
         lambda a, e, c: a*((2*bb + 3)*C - bb) + A*((2*bb + 3)*c - 2*bb - 6) + bb*e + 2*bb*(1 - B)]
    win = [(-6*A, Dd(0)), (Dd(0), 6*B - 2*C), (-(2*bb + 3)*A, Dd(0))]
    J = [[-6*A, Dd(0), 2*(bb + 3)*C], [Dd(0), 6*B - 2*C, -2*B], [(2*bb + 3)*C - bb, bb, A*(2*bb + 3)]]
    det = (J[0][0]*(J[1][1]*J[2][2] - J[1][2]*J[2][1]) - J[0][1]*(J[1][0]*J[2][2] - J[1][2]*J[2][0])
           + J[0][2]*(J[1][0]*J[2][1] - J[1][1]*J[2][0]))
    vol = (win[0][1] - win[0][0])*(win[1][1] - win[1][0])*(win[2][1] - win[2][0])/abs(det)
    return L, win, J, vol


def margin(b, dev):
    L, win, J, vol = region(b)
    vals = [f(*dev) for f in L]
    return min(min(v - lo, hi - v)/(hi - lo) for v, (lo, hi) in zip(vals, win))


def main():
    t0 = time.time()
    out = {'bets': BETS, 'nmax': NMAX, 'asym_nmax': ASYM_NMAX}
    cont = {}
    for b in BETS:
        A, B, C = thresholds(b)
        cont[b] = (A, B, C)
        out[f'cont_{b}'] = {'A': str(A)[:12], 'B': str(B)[:12], 'C': str(C)[:12], 'V3': str(V3(b))[:12]}
    # (2) validation
    brute = count = 0
    for b in BETS:
        A, B, C = (float(v) for v in cont[b])
        for n in range(7, 51):
            T = payoff_tables(n, b) if n <= 22 else None
            r = 2 if n <= 22 else 1
            for al in range(round(n*A) - r, round(n*A) + r + 1):
                for u in range(round(n*C) - r, round(n*C) + r + 1):
                    for w in (u, u + 1, u + 2):
                        for be in range(round(n*B) - r, round(n*B) + r + 1):
                            if not (1 <= al < u <= w < be <= n - 1):
                                continue
                            if T is not None:
                                eq = check_brute(n, b, *profile(n, al, be, u, w), T)[0]
                                brute += 1
                            else:
                                eq = is_equilibrium(n, b, al, be, u, w)
                                count += 1
                            if w == u:
                                assert eq == theorem_conditions(n, b, al, be, u), ('theorem', b, n, al, be, u)
                            elif w == u + 1:
                                Qw = (b + 3)*(w - 2) - b*(n - w)
                                assert not eq or al*Qw == b*(n - 2)*(n - be), ('asym', b, n, al, be, u, w)
                            else:
                                assert not eq, ('w > u+1', b, n, al, be, u, w)
    out['validate_brute'] = brute
    out['validate_count'] = count
    print('(2)', brute, count, round(time.time() - t0, 1), flush=True)
    # (3) full scan
    for b in BETS:
        A, B, C = cont[b]
        L, win, J, vol = region(b)
        sizes, asym, best = [], [], None
        payoffs = []
        for n in range(4, NMAX + 1):
            sol = scan(n, b)
            if n <= ASYM_NMAX:
                asym += [(n,) + s for s in scan_asym(n, b)]
            if sol:
                sizes.append(n)
                for (al, be, g) in sol:
                    dev = (Dd(al) - n*A, Dd(be) - n*B, Dd(g) - n*C)
                    m = margin(b, dev)
                    if n >= 9 and (best is None or m > best[0]):
                        best = (m, n, al, be, g)
                    payoffs.append((n, first_total(n, b, al, be, g), n*(n - 1)*(n - 2)))
        assert [s for s in sizes if 9 <= s <= 150] == NEWMAN[b], (b, sizes[:20])
        assert best[0] > 0                    # the witness lies strictly inside R
        n_last, tot, deals = payoffs[-1]
        rec = {'count': len(sizes), 'first': sizes[:12], 'below150': len([s for s in sizes if s <= 150]),
               'asym_upto300': len(asym), 'asym': [list(t) for t in asym], 'proportion': len(sizes)/NMAX, 'vol': float(vol),
               'last_n': n_last, 'last_payoff': tot/deals, 'V3': float(V3(b))}
        # (4) witness and a large deck size
        m, n1, al1, be1, g1 = best
        rec['witness'] = {'n': n1, 'margin': float(m)}
        qs = np.arange(1, 2*10**7, dtype=np.float64)
        err = np.maximum.reduce([np.abs(qs*float(v) - np.round(qs*float(v))) for v in (A, B, C)])
        q = None
        for idx in np.argsort(err)[:200]:
            qq = int(qs[idx])
            ra, rb, rc = (int((qq*v).to_integral_value()) for v in (A, B, C))
            n2 = n1 + qq
            if theorem_conditions(n2, b, al1 + ra, be1 + rb, g1 + rc):
                q = qq
                rec['large'] = {'q': qq, 'n': n2, 'cuts': [al1 + ra, be1 + rb, g1 + rc],
                                'payoff': first_total(n2, b, al1 + ra, be1 + rb, g1 + rc)/(n2*(n2 - 1)*(n2 - 2))}
                break
        assert q is not None
        out[f'b{b}'] = rec
        print(b, rec['count'], rec['proportion'], rec['vol'], rec['witness'], rec['large']['n'], round(time.time() - t0, 1), flush=True)
    out['seconds'] = round(time.time() - t0)
    json.dump(out, open('data/three.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
