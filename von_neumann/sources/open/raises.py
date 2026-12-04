"""Von Neumann's poker with limit raises: ante 1 each, bet/raise size B, at most k raises after the bet.
P1: check (showdown for 1) or bet (level 1). Responder at level l: fold (loses 1+(l-1)B), call (showdown for 1+lB),
or raise to level l+1 if l <= k. Plans: P1 'C' or ('B', j, t): bet, re-raise j times, then t in {F,K}; P2 'F','K',
('R', j, t): raise j>=1 times, then t. Hands 0..n-1 uniform, independent, ties pay 0."""
import numpy as np
from scipy.optimize import linprog

def plans(k):
    P1 = ['C']
    for j in range(0, k+1):
        if 2*j+1 > k+1: break
        if 2*j+2 <= k+1: P1 += [('B', j, 'F'), ('B', j, 'K')]
        else: P1 += [('B', j, '-')]
    P2 = ['F', 'K']
    for j in range(1, k+2):
        if 2*j > k+1: break
        if 2*j+1 <= k+1: P2 += [('R', j, 'F'), ('R', j, 'K')]
        else: P2 += [('R', j, '-')]
    return P1, P2

def outcome(p1, p2, k, B):
    """Return (kind, amount): kind 'show' -> amount*sign(x-y); kind 'fixed' -> amount to P1."""
    if p1 == 'C': return ('show', 1.0)
    _, j1, t1 = p1
    # level 1 reached; P2 to act
    if p2 == 'F': return ('fixed', 1.0)
    if p2 == 'K': return ('show', 1.0 + B)
    _, j2, t2 = p2
    level = 1; r1 = j1; r2 = j2; actor = 2
    while True:
        if actor == 2:
            if r2 > 0 and level <= k:
                r2 -= 1; level += 1; actor = 1; continue
            t = t2
            if t == 'F': return ('fixed', 1.0 + (level-1)*B)
            return ('show', 1.0 + level*B)
        else:
            if r1 > 0 and level <= k:
                r1 -= 1; level += 1; actor = 2; continue
            t = t1
            if t == 'F': return ('fixed', -(1.0 + (level-1)*B))
            return ('show', 1.0 + level*B)

def payoff_tensor(n, k, B):
    P1, P2 = plans(k)
    sg = np.sign(np.subtract.outer(np.arange(n), np.arange(n)))   # sg[x,y]
    A = np.zeros((len(P1), len(P2), n, n))
    for i, p in enumerate(P1):
        for j, q in enumerate(P2):
            kind, amt = outcome(p, q, k, B)
            A[i, j] = amt*sg if kind == 'show' else amt
    return P1, P2, A

def solve(n, k, B, player=1):
    """LP for player 1 (maximiser) or player 2 (minimiser). Returns value and strategy[hand, plan]."""
    P1, P2, A = payoff_tensor(n, k, B)
    if player == 2:
        A = -np.transpose(A, (1, 0, 3, 2)); P1, P2 = P2, P1
    m1, m2 = len(P1), len(P2)
    nv = n*m1 + n
    c = np.zeros(nv); c[n*m1:] = -1.0/(n*n)
    rows = []
    # w_y - sum_x sum_p r(x,p) A[p,q,x,y] <= 0
    M = np.zeros((n*m2, nv))
    for q in range(m2):
        for y in range(n):
            r = q*n + y
            M[r, :n*m1] = -A[:, q, :, y].T.reshape(-1)        # index x*m1 + p
            M[r, n*m1 + y] = 1.0
    Aeq = np.zeros((n, nv))
    for x in range(n): Aeq[x, x*m1:(x+1)*m1] = 1.0
    res = linprog(c, A_ub=M, b_ub=np.zeros(n*m2), A_eq=Aeq, b_eq=np.ones(n),
                  bounds=[(0, 1)]*(n*m1) + [(None, None)]*n, method='highs')
    strat = res.x[:n*m1].reshape(n, m1)
    val = -res.fun
    return (val if player == 1 else -val), strat, (P1 if player == 1 else P1)

def describe(strat, names, tol=1e-6):
    n = strat.shape[0]; segs = []; cur = None; start = 0
    for x in range(n):
        lab = tuple((names[p] if isinstance(names[p], str) else ''.join(map(str, names[p])), round(strat[x, p], 3))
                    for p in range(len(names)) if strat[x, p] > tol)
        key = tuple(l for l, _ in lab) if all(abs(v-1) < 1e-6 for _, v in lab) else lab
        if key != cur:
            if cur is not None: segs.append((start, x-1, cur))
            cur = key; start = x
    segs.append((start, n-1, cur))
    return segs

if __name__ == "__main__":
    import sys
    n = int(sys.argv[1]); k = int(sys.argv[2]); B = float(sys.argv[3])
    v1, s1, P1 = solve(n, k, B, 1)
    v2, s2, P2 = solve(n, k, B, 2)
    print(f"n={n} k={k} B={B}: value {v1:.6f} (P2 LP {v2:.6f})")
    print("P1:"); [print(f"  {a/n:.4f}-{(b+1)/n:.4f}: {c}") for a, b, c in describe(s1, P1)]
    print("P2:"); [print(f"  {a/n:.4f}-{(b+1)/n:.4f}: {c}") for a, b, c in describe(s2, P2)]
