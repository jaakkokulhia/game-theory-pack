"""A small exact linear-programming routine (two-phase simplex, Bland's rule, fractions), used to decide exactly
whether a support pair carries a Nash equilibrium."""
from fractions import Fraction as F

def simplex_max(c, A_eq, b_eq):
    """maximise c.z subject to A_eq z = b_eq, z >= 0.  Returns (status, value): status 'opt', 'infeasible' or 'unbounded'."""
    m = len(A_eq); n = len(c)
    A = [[F(v) for v in row] for row in A_eq]; b = [F(v) for v in b_eq]
    for i in range(m):
        if b[i] < 0: A[i] = [-v for v in A[i]]; b[i] = -b[i]
    # phase 1: artificials n .. n+m-1
    T = [A[i] + [F(1) if j == i else F(0) for j in range(m)] + [b[i]] for i in range(m)]
    basis = [n + i for i in range(m)]
    def pivot(r, col):
        pv = T[r][col]; T[r] = [v / pv for v in T[r]]
        for i in range(len(T)):
            if i != r and T[i][col] != 0:
                f = T[i][col]; T[i] = [a - f * bb for a, bb in zip(T[i], T[r])]
        basis[r] = col
    def run(cost, allowed):
        while True:
            # reduced costs for maximisation of cost.z
            cb = [cost[j] for j in basis]
            best = None
            for j in allowed:
                if j in basis: continue
                rc = cost[j] - sum(cb[i] * T[i][j] for i in range(m))
                if rc > 0: best = j; break                 # Bland: the first improving column
            if best is None: return 'opt'
            rows = [(T[i][-1] / T[i][best], basis[i], i) for i in range(m) if T[i][best] > 0]
            if not rows: return 'unbounded'
            ratio = min(r_[0] for r_ in rows)
            r = min((r_ for r_ in rows if r_[0] == ratio), key=lambda r_: r_[1])[2]
            pivot(r, best)
    cost1 = [F(0)] * n + [F(-1)] * m
    run(cost1, list(range(n + m)))
    if sum(T[i][-1] for i in range(m) if basis[i] >= n) != 0: return 'infeasible', None
    # drive artificials out of the basis where possible
    for i in range(m):
        if basis[i] >= n:
            col = next((j for j in range(n) if T[i][j] != 0), None)
            if col is not None: pivot(i, col)
    cost2 = [F(v) for v in c] + [F(0)] * m
    st = run(cost2, list(range(n)))
    if st == 'unbounded': return 'unbounded', None
    val = sum(cost2[basis[i]] * T[i][-1] for i in range(m))
    return 'opt', val

def strictly_supported_mix(A, S_rows, S_cols, n):
    """is there a mixed strategy q of the column player with support exactly S_cols such that every row in S_rows is
    a best reply (row payoffs A[t][s])?  Variables: q_s (s in S_cols), eps, u+, u-, slacks."""
    cols = list(S_cols); k = len(cols)
    others = [t for t in range(n) if t not in S_rows]
    # z = [q (k), eps, up, um, slack_pos (k), slack_ub (len(others)), slack_eps]
    nv = k + 3 + k + len(others) + 1
    rows = []; rhs = []
    def row(): return [F(0)] * nv
    r = row()
    for j in range(k): r[j] = F(1)
    rows.append(r); rhs.append(F(1))                                   # sum q = 1
    for t in S_rows:                                                   # sum A q - u = 0
        r = row()
        for j, s in enumerate(cols): r[j] = F(A[t][s])
        r[k + 1] = F(-1); r[k + 2] = F(1); rows.append(r); rhs.append(F(0))
    for i, t in enumerate(others):                                     # sum A q - u + slack = 0
        r = row()
        for j, s in enumerate(cols): r[j] = F(A[t][s])
        r[k + 1] = F(-1); r[k + 2] = F(1); r[k + 3 + k + i] = F(1); rows.append(r); rhs.append(F(0))
    for j in range(k):                                                 # q_j - eps - slack = 0
        r = row(); r[j] = F(1); r[k] = F(-1); r[k + 3 + j] = F(-1); rows.append(r); rhs.append(F(0))
    r = row(); r[k] = F(1); r[-1] = F(1); rows.append(r); rhs.append(F(1))   # eps + slack = 1
    c = [F(0)] * nv; c[k] = F(1)
    st, val = simplex_max(c, rows, rhs)
    return st == 'opt' and val > 0
