"""Item 2: Section 9 of Part I. Writes data/sec9.json."""
import json, random, numpy as np
from fractions import Fraction as Fr
from part1 import gam, is_good, lp_opt, to_rho

def X_of(rbar, a, b):
    S = len(rbar); G1, G2, G3 = gam(rbar, a, b)
    R = min(s for s in range(S) if rbar[s][0] == 1)
    X = min(Fr(1), Fr(G3[R]-G1[R], b))
    for s in range(R+1, S): X = min(X, Fr(G3[s]-G1[s], 2*b))
    for s in range(R):
        if rbar[s][0] > 0: X = min(X, Fr(G2[s]-G1[s], a-b))
        if rbar[s][2] > 0: X = min(X, Fr(G2[s]-G3[s], a-b))
    return R, X

def params(rbar, a, b):
    S = len(rbar); r = [x[0] for x in rbar]; beta = Fr(b, a+b); out = []
    for P in range(S):
        for Q in range(S-P):
            eps = r[0]/beta - 1 if P >= 1 else Fr(0)
            if P >= 1 and not (-1 <= eps <= 1): continue
            if any(r[s] != (beta*(1+eps) if s % 2 == 0 else beta*(1-eps)) for s in range(P)): continue
            if any(r[s] != 0 for s in range(P, P+Q)): continue
            eta = (1 - r[P+Q])*Fr(a+b, a-b)
            if not (0 <= eta < 1) or any(r[s] != 1 for s in range(P+Q+1, S)): continue
            if P != 0 and Q == 0 and eta != 0: continue
            if P >= 1 and r[P-1] == 0: continue
            out.append((P, Q, eps, eta))
    return out

def X_closed(S, a, b, P, Q, eps, eta):
    L = P + Q
    if eta > 0: return P+Q+2, Fr(b)*eta/(a+b)
    eo = eps if (P >= 1 and P % 2 == 1) else 0
    X = min(Fr(1), Fr(a*(L+1) - (a-b)*S - b*Q + b*eo)/b)
    sgn = -1 if P % 2 == 1 else 1
    if P >= 1 and Q == 0: X = min(X, Fr(b)*(a + sgn*b*eps)/((a+b)*(a-b)))
    if P >= 1 and Q >= 1: X = min(X, Fr(b)*(2*Q + sgn*eps)/(a-b))
    if P == 0 and Q >= 1: X = min(X, Fr(S - Q))
    return P+Q+1, X

ratios = [(3,1),(2,1),(3,2),(5,2),(7,3),(4,1),(5,4),(7,2)]
SMAX = 22
random.seed(1); nstrat = ncases = nfail = 0; nlp = nagree = 0
for (a, b) in ratios:
    for S in range(2, SMAX+1):
        n = 4*S; verts = []
        for trial in range(6):
            c = np.zeros(n); c[:S] = np.random.RandomState(trial+100*S).randn(S)
            eq = []
            for t in range(S):
                row = np.zeros(n); row[S+t] = 1; eq.append((row, 0.0))
            r = lp_opt(S, a, b, c, eq); rho = to_rho(r.x, S)
            if is_good(rho, a, b): verts.append(rho)
        cands = list(verts)
        for i in range(len(verts)):
            for j in range(i+1, len(verts)):
                w = Fr(random.randint(1, 9), 10)
                cands.append([tuple(w*verts[i][t][k] + (1-w)*verts[j][t][k] for k in range(3)) for t in range(S)])
        seen = set()
        for rbar in cands:
            if tuple(rbar) in seen: continue
            seen.add(tuple(rbar)); assert is_good(rbar, a, b); nstrat += 1
            R, X = X_of(rbar, a, b)
            for s in range(S):
                if rbar[s][0] != 1: continue
                for x in {X, X*Fr(101,100), X/2, Fr(1), Fr(1,10**6)}:
                    if x <= 0 or x > 1: continue
                    rho = list(rbar); r1, r2, r3 = rho[s]; rho[s] = (r1 - x, x, r3)
                    ncases += 1
                    if ((s == R) and (x <= X)) != is_good(rho, a, b): nfail += 1
        for s in range(S):                       # LP maximum of rho_2^s
            c = np.zeros(n); c[S+s] = -1
            r = lp_opt(S, a, b, c); M = -r.fun
            if M <= 1e-9: continue
            rho = to_rho(r.x, S); assert is_good(rho, a, b)
            rbar = [list(t) for t in rho]; rbar[s] = (rho[s][0]+rho[s][1], Fr(0), rho[s][2]); rbar = [tuple(t) for t in rbar]
            R, X = X_of(rbar, a, b); nlp += 1
            prm = params(rbar, a, b); assert len(prm) == 1
            ok = (R == s) and abs(float(X) - M) < 1e-7 and X_closed(S, a, b, *prm[0]) == (R+1, X)
            nagree += ok
assert nfail == 0 and nagree == nlp

# largest probability of low-then-see over all good strategies, S <= 120 (linear programmes)
scan = {}
for (a, b) in [(3,1),(2,1),(3,2),(5,2),(4,1)]:
    vals = []
    for S in range(1, 121):
        n = 4*S; c = np.zeros(n); c[S:2*S] = -1
        r = lp_opt(S, a, b, c); vals.append(Fr(-r.fun).limit_denominator(1000))
    # smallest period p such that vals[S] == vals[S+p] for all S >= 2
    per = next(p for p in range(1, 60) if all(vals[i] == vals[i+p] for i in range(1, 120-p)))
    scan[f"{a}/{b}"] = dict(min=str(min(vals)), period=per, values=[str(v) for v in vals[1:1+per]], start=2)
out = dict(ratios=len(ratios), smax=SMAX, strategies=nstrat, cases=ncases, lpmax=nlp, scan=scan)
json.dump(out, open('data/sec9.json', 'w'), indent=1)
print(out)
