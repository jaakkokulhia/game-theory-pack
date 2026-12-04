"""Finitely many hands with any number of raises, every number of hands: the theorem and corollary of Section 8.

(a) Every solution of the conditions of Theorem 17, for 14 sequences of stakes and every number of hands up to a
    bound, with and without replacement, is checked from the definition of the game, hand by hand and plan by plan,
    in exact arithmetic, and its total is compared with the formula of the theorem.
(b) The conditions are compared with the direct check on cut points that satisfy the equations of the theorem
    but not necessarily its inequalities: all such cut points in the order for small numbers of hands, and those
    within 2 of the inequalities for larger numbers. Equilibrium and conditions must agree in every case.
(c) For one raise and without replacement, the conditions and the total are compared with Theorem 8 of the
    distributions paper on all cut points of (b).
(d) The corollary: for the stakes of the table, N, the bound n_0 and the residues modulo N of the numbers of hands with
    such equilibria, from all solutions for n < n_0 + N (those for n0 <= n < n0 + N checked directly as in (a)).
Writes data/finite_any.json."""
import json, time
from fractions import Fraction as Fr
import finite_raises as fr
from general import solution

STAKES = [[1, 2], [1, 3], [1, '5/2'], [1, 2, 3], [1, 3, 5], [1, 2, 4], [1, 3, 9], [1, '3/2', '5/2'],
          [1, 2, 4, 8], [1, 3, 9, 27], [1, 3, 5, 7], [1, '5/2', 4, '11/2'], [1, 3, 9, 27, 81], [1, 2, 3, 4, 5]]
NMAX = {1: 120, 2: 220, 3: 330, 4: 400}             # (a): every n up to this bound
EXACT_NMAX = {1: 50, 2: 40, 3: 30, 4: 24}           # (b): all cut points satisfying the equations
SLACK_NMAX = {1: 120, 2: 160, 3: 260, 4: 300}       # (b): cut points within 2 of the inequalities
TABLE = [[1, 2], [1, 3], [1, 2, 3], [1, 3, 5], [1, 2, 4], [1, 3, 9], [1, 2, 4, 8], [1, 3, 9, 27], [1, 3, 9, 27, 81]]


def name(st):
    return ','.join(str(x) for x in st)


def theorem8(st, n, A, Y, C, T):
    """Conditions and total of Theorem 8 of the distributions paper (one raise, without replacement)."""
    s = [Fr(x) for x in st]
    B, R = s[1] - 1, s[2] - s[1]
    P = 2 + 2*B + R
    a1, d1, e1, b1, c1, f1 = A, Y[2], C[1], T[1], C[2], T[2]
    ok = (2 + B)*a1 == B*(n - b1) and 2*(1 + B)*(c1 - b1) == R*(n - c1) and P*(e1 - d1) == R*(n - f1) \
        and abs(2*f1 - c1 - n) <= 1 and 0 <= (2 + B)*d1 - B*n - 2*a1 <= 2 \
        and abs(B*(2*b1 - n - d1) - 2*(1 + B)*(e1 - d1)) <= B
    a = solution(s)['be'][1]
    return ok, a1*(2*n - 1) - a1*a1/a + R*(2*f1 - c1 - n)**2/4


def ranges(rs, N):
    c = sorted(((r + N//2) % N) - N//2 for r in rs)
    out = []
    for r in c:
        if out and r == out[-1][1] + 1:
            out[-1][1] = r
        else:
            out.append([r, r])
    return out


def main():
    t0 = time.time()
    out = {'stakes': [name(st) for st in STAKES], 'nmax': NMAX}
    # (a)
    sols = {False: 0, True: 0}
    sizes = {}
    for rep in (False, True):
        for st in STAKES:
            K = len(st) - 1
            for n in range(2, NMAX[K] + 1):
                for A, Y, C, T in fr.solutions(st, n, replacement=rep):
                    P1, P2 = fr.profile(K, n, A, Y, C, T)
                    ok, tot, _ = fr.check(st, P1, P2, rep)
                    assert ok, ('not an equilibrium', st, rep, n, A, Y, C, T)
                    assert tot == fr.total(st, n, A, Y, C, T, rep), ('total', st, rep, n)
                    sols[rep] += 1
                    sizes.setdefault((name(st), rep), set()).add(n)
    out['a_solutions_deck'] = sols[False]
    out['a_solutions_repl'] = sols[True]
    print('(a)', sols, round(time.time() - t0, 1), flush=True)
    # (b) and (c)
    prof = {False: 0, True: 0}
    eqs = {False: 0, True: 0}
    t8 = 0
    for rep in (False, True):
        for st in STAKES:
            K = len(st) - 1
            for mode, nmax in (('exact', EXACT_NMAX[K]), ('slack', SLACK_NMAX[K])):
                for n in range(2, nmax + 1):
                    it = fr.solutions(st, n, replacement=rep, exact_only=(mode == 'exact'),
                                      slack=(2 if mode == 'slack' else 0))
                    for A, Y, C, T in it:
                        P1, P2 = fr.profile(K, n, A, Y, C, T)
                        ok, tot, _ = fr.check(st, P1, P2, rep)
                        cond = fr.windows(st, n, A, Y, C, T, rep)
                        assert ok == cond, ('disagreement', st, rep, n, A, Y, C, T, ok, cond)
                        prof[rep] += 1
                        eqs[rep] += ok
                        if K == 2 and not rep:
                            ok8, tot8 = theorem8(st, n, A, Y, C, T)
                            assert ok8 == ok and (not ok or tot8 == tot), ('Theorem 8', st, n)
                            t8 += 1
    out['b_profiles_deck'] = prof[False]
    out['b_profiles_repl'] = prof[True]
    out['b_equilibria_deck'] = eqs[False]
    out['b_equilibria_repl'] = eqs[True]
    out['c_theorem8'] = t8
    print('(b)', prof, eqs, '(c)', t8, round(time.time() - t0, 1), flush=True)
    # (d)
    rows = []
    checked_d = 0
    for st in TABLE:
        K = len(st) - 1
        row = {'stakes': name(st), 'K': K}
        for rep in (False, True):
            N, n0, names, x = fr.periodicity(st, rep)
            first = {}
            res = set()
            for n in range(2, n0 + N):
                found = False
                for A, Y, C, T in fr.solutions(st, n, replacement=rep):
                    found = True
                    if n >= n0:
                        P1, P2 = fr.profile(K, n, A, Y, C, T)
                        ok, tot, _ = fr.check(st, P1, P2, rep)
                        assert ok and tot == fr.total(st, n, A, Y, C, T, rep)
                        checked_d += 1
                if found:
                    first.setdefault(n % N, n)
                    if n >= n0:
                        res.add(n % N)
            assert set(first) == res          # a solution below n0 recurs at every later size of its class
            key = 'repl' if rep else 'deck'
            row['N'] = N
            row[key + '_n0'] = n0
            row[key + '_count'] = len(res)
            row[key + '_ranges'] = ranges(res, N)
            row[key + '_smallest'] = min(first.values())
            if not rep:
                assert 0 in res and 1 % N in res
            else:
                assert 0 in res
        rows.append(row)
        print(row['stakes'], N, row['deck_count'], row['repl_count'], round(time.time() - t0, 1), flush=True)
    out['d_rows'] = rows
    out['d_checked'] = checked_d
    # the pattern for pot-limit betting: residues for K bets = residues for K-1 bets + {0, +-N_{K-1}}
    pot = [r for r in rows if r['stakes'].startswith('1,3,9') or r['stakes'] == '1,3']
    pattern = True
    for prev, cur in zip(pot, pot[1:]):
        for key in ('deck', 'repl'):
            Np, Nc = prev['N'], cur['N']
            rp = {r % Np for a, b in prev[key + '_ranges'] for r in range(a, b + 1)}
            rp_c = {((r + Np//2) % Np) - Np//2 for r in rp}
            want = {(r + e*Np) % Nc for r in rp_c for e in (-1, 0, 1)}
            got = {r % Nc for a, b in cur[key + '_ranges'] for r in range(a, b + 1)}
            pattern &= (want == got)
    out['d_pot_pattern'] = pattern
    out['seconds'] = round(time.time() - t0)
    json.dump(out, open('data/finite_any.json', 'w'), indent=1)
    print('done', out['seconds'], 's; pot pattern', pattern)


if __name__ == '__main__':
    main()
