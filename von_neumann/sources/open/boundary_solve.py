"""Solve the boundary indifference equations of a guessed interval structure exactly (Fractions).
P1 = [(lo, hi, plan)], P2s = [[(lo, hi, plan)] per size]; lo/hi are names (str) or numbers 0/1.
`approx` gives approximate values of the names, which fix the order of all boundaries."""
from fractions import Fraction as Fr
from multi import outcome
from ratfun_lin import Lin

def lin(v): return v if isinstance(v, Lin) else (Lin.var(v) if isinstance(v, str) else Lin.const(Fr(v)))

def term(stake, lo, hi, z, approx):
    """stake * [ (min(hi,z)-lo)^+ - (hi-max(lo,z))^+ ] using the order given by approx."""
    av = lambda u: approx[u] if isinstance(u, str) else float(u)
    if av(z) <= av(lo): return (lin(lo) - lin(hi))*stake
    if av(z) >= av(hi): return (lin(hi) - lin(lo))*stake
    return ((lin(z) - lin(lo)) - (lin(hi) - lin(z)))*stake

def pay1(z, p, P2s, S, approx):
    if p[0] == 'C': return lin(z)*2 - Lin.const(Fr(1))
    i = p[0]; tot = Lin.const(Fr(0))
    for lo, hi, q in P2s[i]:
        kind, amt = outcome(p[1:], q, S[i])
        tot = tot + ((lin(hi) - lin(lo))*amt if kind == 'fix' else term(amt, lo, hi, z, approx))
    return tot

def pay2(z, i, q, P1, S, approx):
    tot = Lin.const(Fr(0))
    for lo, hi, p in P1:
        if p[0] != i: continue
        kind, amt = outcome(p[1:], q, S[i])
        tot = tot + ((lin(hi) - lin(lo))*(-amt) if kind == 'fix' else term(amt, lo, hi, z, approx))
    return tot

def equations(P1, P2s, S, approx):
    eqs = []
    for k in range(len(P1)-1):
        z = P1[k][1]; eqs.append(pay1(z, P1[k][2], P2s, S, approx) - pay1(z, P1[k+1][2], P2s, S, approx))
    for i, st in enumerate(P2s):
        for k in range(len(st)-1):
            z = st[k][1]; eqs.append(pay2(z, i, st[k][2], P1, S, approx) - pay2(z, i, st[k+1][2], P1, S, approx))
    return eqs

def solve(P1, P2s, S, approx):
    eqs = equations(P1, P2s, S, approx)
    names = sorted({v for e in eqs for v in e.c})
    import numpy as np
    A = [[e.c.get(v, Fr(0)) for v in names] for e in eqs]; b = [-e.k for e in eqs]
    # exact Gauss-Jordan with pivot search; report rank
    M = [row[:] + [bb] for row, bb in zip(A, b)]; r = 0; piv = []
    for col in range(len(names)):
        pr = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
        if pr is None: continue
        M[r], M[pr] = M[pr], M[r]; pv = M[r][col]; M[r] = [x/pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col]; M[i] = [a - f*c for a, c in zip(M[i], M[r])]
        piv.append(col); r += 1
    incons = [i for i in range(r, len(M)) if M[i][-1] != 0]
    sol = {names[c]: M[i][-1] for i, c in enumerate(piv)} if len(piv) == len(names) else None
    return sol, dict(eqs=len(eqs), unknowns=len(names), rank=r, inconsistent=len(incons), free=[names[c] for c in range(len(names)) if c not in piv])
