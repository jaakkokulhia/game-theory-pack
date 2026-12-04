"""Game with simultaneous bids a_1 > ... > a_m (no seeing: the lower bidder pays his own bid), hands 1..S.
S*gamma_j^s = a_j (sum_{t>s} r_j^t - sum_{t<s} r_j^t) + a_j sum_{i<j} R_i - sum_{i>j} a_i R_i."""
import numpy as np, sys
from fractions import Fraction as Fr
from scipy.optimize import linprog

def gam(rho, a):
    S, m = len(rho), len(a); R = [sum(rho[t][i] for t in range(S)) for i in range(m)]
    G = []
    for s in range(S):
        row = []
        for j in range(m):
            v = a[j]*(sum(rho[t][j] for t in range(s+1, S)) - sum(rho[t][j] for t in range(s)))
            v += a[j]*sum(R[i] for i in range(j)) - sum(a[i]*R[i] for i in range(j+1, m))
            row.append(v)
        G.append(row)
    return G

def is_good(rho, a):
    G = gam(rho, a)
    return all(G[s][j] == min(G[s]) for s in range(len(rho)) for j in range(len(a)) if rho[s][j] > 0)

def lp(S, a, cvec=None, extra=None):
    m = len(a); nv = S*m + S
    rows = []
    for s in range(S):
        for j in range(m):
            row = np.zeros(nv); row[S*m + s] = 1.0
            for t in range(S):
                if t > s: row[t*m + j] -= a[j]
                elif t < s: row[t*m + j] += a[j]
                for i in range(j): row[t*m + i] -= a[j]
                for i in range(j+1, m): row[t*m + i] += a[i]
            rows.append(row)
    row = np.zeros(nv); row[S*m:] = -1; rows.append(row)
    Aeq = np.zeros((S, nv))
    for t in range(S): Aeq[t, t*m:(t+1)*m] = 1
    c = np.zeros(nv) if cvec is None else cvec
    A_ub = np.array(rows); b_ub = np.zeros(len(rows))
    if extra is not None:
        A_ub = np.vstack([A_ub] + [e[0] for e in extra]); b_ub = np.append(b_ub, [e[1] for e in extra])
    r = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=Aeq, b_eq=np.ones(S), bounds=[(0, 1)]*(S*m) + [(None, None)]*S, method='highs')
    return r

def ranges(S, a):
    """min and max of every rho_j^s over good strategies."""
    m = len(a); lo = np.zeros((S, m)); hi = np.zeros((S, m))
    for s in range(S):
        for j in range(m):
            c = np.zeros(S*m + S); c[s*m + j] = 1
            lo[s, j] = lp(S, a, c).fun; hi[s, j] = -lp(S, a, -c).fun
    return lo, hi

if __name__ == "__main__":
    S = int(sys.argv[1]); a = [Fr(x) for x in sys.argv[2].split(',')]
    lo, hi = ranges(S, [float(x) for x in a])
    for s in range(S):
        print(s+1, " ".join(f"[{lo[s,j]:.3f},{hi[s,j]:.3f}]" for j in range(len(a))))
