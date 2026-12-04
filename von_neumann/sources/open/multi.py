"""Alternating game with several bet sizes and raises. P1: check (showdown for 1) or bet size i; after size i the
stakes are S[i] = (1, s_1, ..., s_K). Plans P1: ('C',) or (i, j, t); P2 per size: ('F',), ('K',), ('R', j, t).
LP on n equally likely hands (ties pay 0); lexicographic refinement against the uniformly mixed opponent."""
import numpy as np, sys
from scipy.optimize import linprog

def plans_size(K):
    P1 = []; P2 = [('F',), ('K',)]
    for j in range(0, K+1):
        if 2*j+1 > K: break
        P1 += [(j, 'F'), (j, 'K')] if 2*j+2 <= K else [(j, '-')]
    for j in range(1, K+1):
        if 2*j > K: break
        P2 += [('R', j, 'F'), ('R', j, 'K')] if 2*j+1 <= K else [('R', j, '-')]
    return P1, P2

def outcome(p1, p2, s):
    K = len(s) - 1; j1, t1 = p1
    if p2[0] == 'F': return ('fix', s[0])
    if p2[0] == 'K': return ('show', s[1])
    r1, r2 = j1, p2[1]; level = 1; actor = 2
    while True:
        if actor == 2:
            if r2 > 0 and level < K: r2 -= 1; level += 1; actor = 1; continue
            return ('fix', s[level-1]) if p2[2] == 'F' else ('show', s[level])
        if r1 > 0 and level < K: r1 -= 1; level += 1; actor = 2; continue
        return ('fix', -s[level-1]) if t1 == 'F' else ('show', s[level])

def build(n, stakes):
    sg = np.sign(np.subtract.outer(np.arange(n), np.arange(n)))      # [x, y]
    blocks = []
    for s in stakes:
        P1, P2 = plans_size(len(s)-1)
        A = np.zeros((len(P1), len(P2), n, n))
        for a, p in enumerate(P1):
            for b, q in enumerate(P2):
                kind, amt = outcome(p, q, s)
                A[a, b] = amt*sg if kind == 'show' else amt
        blocks.append((P1, P2, A))
    return sg, blocks

def solve_p1(n, stakes, lex=True):
    sg, blocks = build(n, stakes)
    names = [('C',)] + [(i,) + p for i, (P1, _, _) in enumerate(blocks) for p in P1]
    m1 = len(names); nw = sum(len(P2) for _, P2, _ in blocks)   # w per (y, size)
    nv = n*m1 + n*len(blocks)
    c = np.zeros(nv)
    c[0:n*m1:m1] = -sg.sum(axis=1)                               # check: sum_y sgn(x-y)
    for i in range(len(blocks)): c[n*m1 + i*n: n*m1 + (i+1)*n] = -1.0
    rows = []; off = 1
    for i, (P1, P2, A) in enumerate(blocks):
        for q in range(len(P2)):
            for y in range(n):
                row = np.zeros(nv)
                for a in range(len(P1)):
                    row[np.arange(n)*m1 + off + a] = -A[a, q, :, y]
                row[n*m1 + i*n + y] = 1.0
                rows.append(row)
        off += len(P1)
    M = np.array(rows); b = np.zeros(len(rows))
    Aeq = np.zeros((n, nv))
    for x in range(n): Aeq[x, x*m1:(x+1)*m1] = 1
    bounds = [(0, 1)]*(n*m1) + [(None, None)]*(n*len(blocks))
    r = linprog(c, A_ub=M, b_ub=b, A_eq=Aeq, b_eq=np.ones(n), bounds=bounds, method='highs')
    val = -r.fun/(n*n); strat = r.x[:n*m1].reshape(n, m1)
    if lex:
        # secondary objective: payoff against the uniformly mixed opponent
        sec = np.zeros(nv); sec[0:n*m1:m1] = -sg.sum(axis=1)
        off = 1
        for P1, P2, A in blocks:
            for a in range(len(P1)): sec[np.arange(n)*m1 + off + a] = -A[a].mean(axis=0).sum(axis=1)
            off += len(P1)
        M2 = np.vstack([M, c]); b2 = np.append(b, r.fun + 1e-7*n)
        r2 = linprog(sec, A_ub=M2, b_ub=b2, A_eq=Aeq, b_eq=np.ones(n), bounds=bounds, method='highs')
        strat = r2.x[:n*m1].reshape(n, m1)
    return val, strat, names

def solve_p2(n, stakes, lex=True):
    """P2's strategy: per (y, size) a distribution over plans. Minimise sum_x v_x."""
    sg, blocks = build(n, stakes)
    sizes = [len(P2) for _, P2, _ in blocks]; offs = np.cumsum([0] + [n*k for k in sizes])
    nr = offs[-1]; nv = nr + n
    c = np.zeros(nv); c[nr:] = 1.0
    rows = []; rhs = []
    for x in range(n):                                    # v_x >= check payoff
        row = np.zeros(nv); row[nr + x] = -1; rows.append(row); rhs.append(-sg[x].sum())
    for i, (P1, P2, A) in enumerate(blocks):
        for a in range(len(P1)):
            for x in range(n):
                row = np.zeros(nv)
                for q in range(len(P2)): row[offs[i] + np.arange(n)*len(P2) + q] = A[a, q, x, :]
                row[nr + x] = -1; rows.append(row); rhs.append(0.0)
    M = np.array(rows); b = np.array(rhs)
    Aeq = np.zeros((n*len(blocks), nv))
    for i, k in enumerate(sizes):
        for y in range(n): Aeq[i*n + y, offs[i] + y*k: offs[i] + (y+1)*k] = 1
    bounds = [(0, 1)]*nr + [(None, None)]*n
    r = linprog(c, A_ub=M, b_ub=b, A_eq=Aeq, b_eq=np.ones(n*len(blocks)), bounds=bounds, method='highs')
    val = r.fun/(n*n)
    if lex:
        sec = np.zeros(nv)
        for i, (P1, P2, A) in enumerate(blocks):
            for q in range(len(P2)): sec[offs[i] + np.arange(n)*len(P2) + q] = A[:, q].mean(axis=0).sum(axis=0)
        M2 = np.vstack([M, c]); b2 = np.append(b, r.fun + 1e-7*n)
        r2 = linprog(sec, A_ub=M2, b_ub=b2, A_eq=Aeq, b_eq=np.ones(n*len(blocks)), bounds=bounds, method='highs')
        x = r2.x
    else: x = r.x
    strats = [x[offs[i]:offs[i+1]].reshape(n, sizes[i]) for i in range(len(blocks))]
    return val, strats, [P2 for _, P2, _ in blocks]

def segments(strat, names, n, tol=1e-6):
    out = []; cur = None; start = 0
    for x in range(n):
        lab = tuple((''.join(map(str, names[p])), round(strat[x, p], 2)) for p in range(len(names)) if strat[x, p] > tol)
        key = tuple(l for l, _ in lab) if all(abs(v-1) < 1e-6 for _, v in lab) else lab
        if key != cur:
            if cur is not None: out.append((start, x, cur))
            cur = key; start = x
    out.append((start, n, cur))
    return out

if __name__ == "__main__":
    n = int(sys.argv[1]); stakes = eval(sys.argv[2])
    v1, s1, N1 = solve_p1(n, stakes); v2, s2, N2 = solve_p2(n, stakes)
    print(f"n={n} stakes={stakes} value P1-LP {v1:.6f} P2-LP {v2:.6f}")
    for a, b, k in segments(s1, N1, n): print(f"  P1 {a/n:.4f}-{b/n:.4f} {k}")
    for i in range(len(stakes)):
        for a, b, k in segments(s2[i], N2[i], n): print(f"  P2[size {i}] {a/n:.4f}-{b/n:.4f} {k}")
