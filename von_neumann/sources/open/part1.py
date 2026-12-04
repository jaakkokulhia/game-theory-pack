"""The discrete original variant (GMvN Part I): payoffs, goodness test, LP over good strategies."""
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

def gam(rho, a, b):
    """S*gamma_i^s of (2.2.a-c) for player 1's strategy rho = [(r1,r2,r3)]*S (hands 1..S)."""
    S = len(rho)
    G1, G2, G3 = [], [], []
    for s in range(S):
        g1 = g2 = g3 = 0
        for t in range(S):
            r1, r2, r3 = rho[t]
            if t < s:
                g1 += -a*r1 - a*r2 - b*r3; g2 += -a*r1 - b*r2 - b*r3; g3 += b*r1 - b*r2 - b*r3
            elif t > s:
                g1 += a*r1 + a*r2 - b*r3;  g2 += a*r1 + b*r2 + b*r3;  g3 += b*r1 + b*r2 + b*r3
            else:
                g1 += -b*r3; g3 += b*r1
        G1.append(g1); G2.append(g2); G3.append(g3)
    return G1, G2, G3

def is_good(rho, a, b):
    G = gam(rho, a, b)
    for s in range(len(rho)):
        m = min(G[0][s], G[1][s], G[2][s])
        for i in range(3):
            if rho[s][i] > 0 and G[i][s] != m:
                return False
    return True

def lp_matrices(S, a, b):
    """Variables x = (rho_1^1..rho_1^S, rho_2^1.., rho_3^1.., m_1..m_S)."""
    n = 4*S
    def idx(i, t): return i*S + t
    Aub, bub = [], []
    for s in range(S):
        for i in range(3):
            row = np.zeros(n)
            # m_s - G_i[s](rho) <= 0
            row[3*S + s] = 1.0
            for t in range(S):
                if i == 0:
                    if t < s: c = (-a, -a, -b)
                    elif t > s: c = (a, a, -b)
                    else: c = (0, 0, -b)
                elif i == 1:
                    if t < s: c = (-a, -b, -b)
                    elif t > s: c = (a, b, b)
                    else: c = (0, 0, 0)
                else:
                    if t < s: c = (b, -b, -b)
                    elif t > s: c = (b, b, b)
                    else: c = (b, 0, 0)
                for j in range(3):
                    row[idx(j, t)] -= c[j]
            Aub.append(row); bub.append(0.0)
    row = np.zeros(n); row[3*S:] = -1.0; Aub.append(row); bub.append(0.0)   # sum m >= 0
    Aeq, beq = [], []
    for t in range(S):
        row = np.zeros(n); row[[idx(0,t), idx(1,t), idx(2,t)]] = 1.0; Aeq.append(row); beq.append(1.0)
    bounds = [(0, 1)]*(3*S) + [(None, None)]*S
    return np.array(Aub), np.array(bub), np.array(Aeq), np.array(beq), bounds

def lp_opt(S, a, b, cvec, extra_eq=None):
    Aub, bub, Aeq, beq, bounds = lp_matrices(S, a, b)
    if extra_eq:
        for (row, val) in extra_eq:
            Aeq = np.vstack([Aeq, row]); beq = np.append(beq, val)
    r = linprog(cvec, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=bounds, method='highs')
    return r

def to_rho(x, S, den=10**6):
    rho = []
    for t in range(S):
        r1 = Fr(x[t]).limit_denominator(den); r2 = Fr(x[S+t]).limit_denominator(den)
        r3 = 1 - r1 - r2
        rho.append((r1, r2, r3))
    return rho
