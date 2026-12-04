"""Finitely many hands with any number of raises (stakes 1 = s_0 < s_1 < ... < s_K): strategies with whole-number
cut points in the order of Theorem 7, on the cards 0, ..., n-1 dealt without replacement (a deck) or with
replacement (n equally likely hands, equal hands splitting the pot).

The strategies: the first player bets with k < A (bluffs, folding to the second bet), checks with A <= k < T_1 and
bets with k >= T_1; a player facing the l-th bet folds with his own bluffs, and with his other cards k (all cards
if l = 1, the cards k >= T_{l-1} otherwise) folds for k < Y_{l+1}, makes the (l+1)-th bet as a bluff (folding to
the next) for Y_{l+1} <= k < C_l, calls for C_l <= k < T_{l+1} and makes the (l+1)-th bet for k >= T_{l+1}, where
Y_{K+1} = C_K and T_{K+1} = n. Order: 0 <= A < Y_2 < C_1 < T_1 < Y_3 < C_2 < T_2 < ... < C_K < T_K < n.

Conditions of the theorem (b_1 = A, b_l = C_{l-1} - Y_l, v_l = n - T_l, f_l = b_{l-1} + Y_{l+1} - T_{l-1}):
  (E) sigma_l b_l = d_l v_l (1 <= l <= K);  (G) sigma_l f_l = (s_l - s_{l-2})(b_{l-1} + v_{l-1}) (2 <= l <= K);
  (W) A <= T_0 <= A + 1 (deck) or |T_0 - A| <= 1/2 (with replacement), and |T_l - z_l| <= 1/2 (1 <= l <= K),
      where T_0 = (sigma_1 Y_2 - d_1 n)/2 and z_l = (s_l C_l - s_{l-1} T_{l-1})/d_l.
Total of the first player over all deals: A(n - 1 - A + T_0) + sum_l (-1)^(l+1) d_l v_l (T_l - z_l) for a deck,
and A(n - A + T_0) + the same sum with replacement."""
from fractions import Fraction as Fr
from math import floor, ceil
from multi import plans_size, outcome


def stakes(st):
    s = [Fr(x) for x in st]
    assert s[0] == 1 and all(x < y for x, y in zip(s, s[1:]))
    K = len(s) - 1
    d = [None] + [s[l] - s[l-1] for l in range(1, K+1)]
    sg = [None] + [s[l-1] + s[l] for l in range(1, K+1)]
    return s, K, d, sg


def full_Y(K, Y, C):
    YY = dict(Y)
    YY[K+1] = C[K]
    return YY


def in_order(K, n, A, Y, C, T):
    seq = [A] + ([Y[2]] if K >= 2 else []) + [C[1], T[1]]
    for l in range(2, K+1):
        seq += ([Y[l+1]] if l < K else []) + [C[l], T[l]]
    return A >= 0 and all(x < y for x, y in zip(seq, seq[1:])) and seq[-1] < n


def counts(st, n, A, Y, C, T):
    s, K, d, sg = stakes(st)
    YY = full_Y(K, Y, C)
    b = {1: A}
    b.update({l: C[l-1] - YY[l] for l in range(2, K+1)})
    v = {l: n - T[l] for l in range(1, K+1)}
    f = {l: b[l-1] + YY[l+1] - T[l-1] for l in range(2, K+1)}
    return b, v, f


def switch_points(st, n, A, Y, C, T):
    """T_0 and z_1, ..., z_K."""
    s, K, d, sg = stakes(st)
    YY = full_Y(K, Y, C)
    TT = dict(T)
    TT[0] = (sg[1]*YY[2] - d[1]*n)/2
    z = {l: (s[l]*C[l] - s[l-1]*TT[l-1])/d[l] for l in range(1, K+1)}
    return TT[0], z


def equations(st, n, A, Y, C, T):
    s, K, d, sg = stakes(st)
    b, v, f = counts(st, n, A, Y, C, T)
    return all(sg[l]*b[l] == d[l]*v[l] for l in range(1, K+1)) and \
        all(sg[l]*f[l] == (s[l] - s[l-2])*(b[l-1] + v[l-1]) for l in range(2, K+1))


def windows(st, n, A, Y, C, T, replacement=False):
    s, K, d, sg = stakes(st)
    T0, z = switch_points(st, n, A, Y, C, T)
    first = abs(T0 - A) <= Fr(1, 2) if replacement else A <= T0 <= A + 1
    return first and all(abs(T[l] - z[l]) <= Fr(1, 2) for l in range(1, K+1))


def conditions(st, n, A, Y, C, T, replacement=False):
    K = len(st) - 1
    return in_order(K, n, A, Y, C, T) and equations(st, n, A, Y, C, T) and windows(st, n, A, Y, C, T, replacement)


def total(st, n, A, Y, C, T, replacement=False):
    """The first player's total over all deals, by the formula of the theorem."""
    s, K, d, sg = stakes(st)
    T0, z = switch_points(st, n, A, Y, C, T)
    base = A*(n - A + T0) if replacement else A*(n - 1 - A + T0)
    return base + sum((-1)**(l+1)*d[l]*(n - T[l])*(T[l] - z[l]) for l in range(1, K+1))


def _ints(lo, hi):
    return range(ceil(lo), floor(hi) + 1)


def solutions(st, n, replacement=False, exact_only=False, slack=0):
    """All cut points in the order that satisfy (E) and (G) and, unless exact_only, (W). With slack > 0 the cut
    points chosen through the inequalities may lie up to `slack` outside them and (W) is not required.
    Yields (A, Y, C, T) with dicts Y (keys 2..K), C and T (keys 1..K)."""
    s, K, d, sg = stakes(st)
    mode = 'exact' if exact_only else ('slack' if slack else 'windows')
    lo0, hi0 = (Fr(-1, 2), Fr(1, 2)) if replacement else (Fr(0), Fr(1))
    half = Fr(1, 2)
    for A in range(0, n):
        T1 = n - sg[1]*A/d[1]
        if T1.denominator != 1 or not (A < T1 < n):
            continue
        T1 = int(T1)

        def accept(Y, C, T):
            if not (in_order(K, n, A, Y, C, T) and equations(st, n, A, Y, C, T)):
                return False
            return mode != 'windows' or windows(st, n, A, Y, C, T, replacement)

        # Y_2 (= C_1 if K = 1) from A + lo0 <= T_0 <= A + hi0
        if mode == 'exact':
            ycands = _ints(A + 1, T1 - 1)
        else:
            ycands = _ints((2*(A + lo0) + d[1]*n)/sg[1] - slack, (2*(A + hi0) + d[1]*n)/sg[1] + slack)
        if K == 1:
            for C1 in ycands:
                if accept({}, {1: C1}, {1: T1}):
                    yield A, {}, {1: C1}, {1: T1}
            continue

        def rec(l, Y, C, T, b):
            # known: T_1..T_l, Y_2..Y_{l+1}, C_1..C_{l-1}, b_1..b_l
            if l == K:
                C2 = dict(C)
                C2[K] = Y[K+1]
                Y2 = {k: x for k, x in Y.items() if k <= K}
                if accept(Y2, C2, T):
                    yield A, Y2, C2, dict(T)
                return
            if mode == 'exact':
                ccands = _ints(Y[l+1] + 1, T[l] - 1)
            else:
                prev = (sg[1]*Y[2] - d[1]*n)/2 if l == 1 else s[l-1]*T[l-1]
                ccands = _ints((d[l]*(T[l] - half) + prev)/s[l] - slack, (d[l]*(T[l] + half) + prev)/s[l] + slack)
            for Cl in ccands:
                if not (Y[l+1] < Cl < T[l]):
                    continue
                bn = Cl - Y[l+1]
                Tn = n - sg[l+1]*bn/d[l+1]
                if Tn.denominator != 1 or not (T[l] < Tn < n):
                    continue
                Yn = T[l] - b[l] + (s[l+1] - s[l-1])*(b[l] + n - T[l])/sg[l+1]
                if Yn.denominator != 1:
                    continue
                C2 = dict(C); C2[l] = Cl
                T2 = dict(T); T2[l+1] = int(Tn)
                Y2 = dict(Y); Y2[l+2] = int(Yn)
                b2 = dict(b); b2[l+1] = bn
                yield from rec(l + 1, Y2, C2, T2, b2)

        for Y2v in ycands:
            if A < Y2v < T1:
                yield from rec(1, {2: Y2v}, {}, {1: T1}, {1: A})


def profile(K, n, A, Y, C, T):
    """The strategies as segments (lo, hi, plan): plans ('C',) or (0, j, t) for the first player and ('F',), ('K',)
    or ('R', j, t) for the second, as in multi.py (one bet size)."""
    YY = full_Y(K, Y, C)

    def last(j, me):        # after j own further bets, can a further bet still come to me?
        lev = 2*j + 1 if me == 1 else 2*j
        return 'F' if lev + 1 <= K else '-'
    P1 = [(0, A, (0, 0, last(0, 1))), (A, T[1], ('C',))]
    P2 = [(0, YY[2], ('F',))]

    def chain(start, l, me, segs):
        j = 0 if me == 1 else 1
        lo = start
        while True:
            if l > K:
                segs.append((lo, n, (0, j, '-') if me == 1 else ('R', j, '-')))
                return
            mk = (lambda e, jj=j: (0, jj, e)) if me == 1 else (lambda e, jj=j: ('R', jj, e))
            segs.append((lo, YY[l+1], mk('F')))
            if l < K:
                segs.append((YY[l+1], C[l], (0, j+1, last(j+1, me)) if me == 1 else ('R', j+1, last(j+1, me))))
            hi = T[l+1] if l < K else n
            segs.append((C[l], hi, mk('K')))
            if l == K:
                return
            lo = hi
            j += 1
            l += 2
    if K >= 2:
        chain(T[1], 2, 1, P1)
        P2 += [(YY[2], C[1], ('R', 1, last(1, 2))), (C[1], T[2], ('K',))]
        chain(T[2], 3, 2, P2)
    else:
        P2 += [(C[1], n, ('K',))]
        P1 += [(T[1], n, (0, 0, '-'))]
    P1 = [x for x in P1 if x[1] > x[0]]
    P2 = [x for x in P2 if x[1] > x[0]]
    return P1, P2


def check(st, P1, P2, replacement=False):
    """Direct check from the definition of the game: for every card of each player and every plan, the total
    against the other player's cards, by sums over the segments (exact arithmetic). Returns (equilibrium?, the
    first player's total over all deals, the number of (card, plan) pairs compared)."""
    from math import lcm
    s = [Fr(x) for x in st]
    scale = lcm(*[x.denominator for x in s])
    s = [int(x*scale) for x in s]          # whole-number payments; totals are divided by `scale` at the end
    K = len(s) - 1
    n = P1[-1][1]
    pl1, pl2 = plans_size(K)
    A1 = [('C',)] + [(0,) + p for p in pl1]

    def pay(k, me, plan, opp):
        tot = 0
        for lo, hi, q in opp:
            below = max(0, min(hi, k) - lo)
            above = max(0, hi - max(lo, k + 1))
            num = hi - lo - (0 if replacement or not (lo <= k < hi) else 1)
            if me == 1:
                kind, amt = ('show', s[0]) if plan[0] == 'C' else outcome(plan[1:], q, s)
            elif q[0] == 'C':
                kind, amt = 'show', s[0]
            else:
                kind, amt = outcome(q[1:], plan, s)
                if kind == 'fix':
                    amt = -amt
            tot += amt*num if kind == 'fix' else amt*(below - above)
        return tot

    def owner(segs, k):
        for lo, hi, p in segs:
            if lo <= k < hi:
                return p
    compared = 0
    total1 = 0
    for k in range(n):
        own = owner(P1, k)
        vals = {p: pay(k, 1, p, P2) for p in A1}
        compared += len(vals)
        if vals[own] < max(vals.values()):
            return False, None, compared
        total1 += vals[own]
    for k in range(n):
        own = owner(P2, k)
        vals = {q: pay(k, 2, q, P1) for q in pl2}
        compared += len(vals)
        if vals[own] < max(vals.values()):
            return False, None, compared
    return True, Fr(total1, scale), compared


def linear_form(st, replacement=False):
    """The cut points as affine functions of the number of hands n and of the deviations eps = T_0 - A and
    delta_l = T_l - z_l: X = n x* + eps L_eps + sum_l delta_l L_l, from (E), (G) and the definitions of T_0, z_l.
    Returns the names of the cut points in the order of the chain, x*, the dict L and the box of (eps, delta)."""
    from ratfun import solve_linear
    s, K, d, sg = stakes(st)
    names = ['A'] + ['Y2'] * (K >= 2) + ['C1', 'T1']
    for l in range(2, K+1):
        names += ([f'Y{l+1}'] if l < K else []) + [f'C{l}', f'T{l}']
    idx = {x: i for i, x in enumerate(names)}
    m = len(names)

    def Yn(l):          # Y_l, with Y_{K+1} = C_K
        return f'C{K}' if l == K + 1 else f'Y{l}'
    params = ['n', 'eps'] + [f'd{l}' for l in range(1, K+1)]
    rows = []           # (coefficients over names, coefficients over params)

    def add(row, key, c):
        row[key] = row.get(key, 0) + c

    def b(row, l, c):   # c * b_l
        if l == 1:
            add(row, 'A', c)
        else:
            add(row, f'C{l-1}', c)
            add(row, Yn(l), -c)
    for l in range(1, K+1):                     # (E): sigma_l b_l + d_l T_l = d_l n
        r = {}
        b(r, l, sg[l])
        add(r, f'T{l}', d[l])
        rows.append((r, {'n': d[l]}))
    for l in range(2, K+1):                     # (G)
        r = {}
        q = s[l] - s[l-2]
        b(r, l-1, sg[l] - q)
        add(r, Yn(l+1), sg[l])
        add(r, f'T{l-1}', -sg[l] + q)
        rows.append((r, {'n': q}))
    r = {}                                      # T_0 - A = eps:  sigma_1 Y_2 / 2 - A = eps + d_1 n / 2
    add(r, Yn(2), sg[1]/2)
    add(r, 'A', -1)
    rows.append((r, {'eps': 1, 'n': d[1]/2}))
    for l in range(1, K+1):                     # T_l - z_l = delta_l
        r = {}
        add(r, f'T{l}', 1)
        add(r, f'C{l}', -s[l]/d[l])
        if l == 1:
            add(r, 'A', 1/d[1])
            rows.append((r, {f'd{l}': 1, 'eps': -1/d[1]}))
        else:
            add(r, f'T{l-1}', s[l-1]/d[l])
            rows.append((r, {f'd{l}': 1}))
    assert len(rows) == m
    M = [[Fr(r.get(x, 0)) for x in names] for r, _ in rows]
    sol = {}
    for p in params:
        sol[p] = solve_linear(M, [Fr(pr.get(p, 0)) for _, pr in rows])
    half = Fr(1, 2)
    box = {'eps': (-half, half) if replacement else (Fr(0), Fr(1))}
    box.update({f'd{l}': (-half, half) for l in range(1, K+1)})
    return names, sol['n'], {p: sol[p] for p in params if p != 'n'}, box


def periodicity(st, replacement=False):
    """N (common denominator of the continuous cut points) and n_0 such that for n >= n_0 every whole-number
    solution of (E), (G) and (W) is in the order, so that the set of solutions at n + N is the set at n shifted
    by N x*."""
    from math import lcm
    names, x, L, box = linear_form(st, replacement)
    N = lcm(*[v.denominator for v in x])
    gaps = [(x[0], [L[p][0] for p in L], 'A>=0')]
    for i in range(len(names) - 1):
        gaps.append((x[i+1] - x[i], [L[p][i+1] - L[p][i] for p in L], names[i] + '<' + names[i+1]))
    gaps.append((1 - x[-1], [-L[p][-1] for p in L], names[-1] + '<n'))
    n0 = 1
    for g, coeffs, _ in gaps:
        assert g > 0
        worst = sum(min(c*lo, c*hi) for c, (lo, hi) in zip(coeffs, [box[p] for p in L]))
        if worst < 0:
            n0 = max(n0, floor(-worst/g) + 1)
    return N, n0, names, x
