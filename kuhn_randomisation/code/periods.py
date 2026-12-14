"""Least numbers of outcomes for each player and bet (Theorems A and B): e2 = lcd(phi, psi), e1 = lcd(pi, sigma) when phi, psi > 0."""
import os, sys, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from kuhn_beta import params, n0, n1

def thresholds(beta):
    b = Fr(beta)
    a = 2 * b / ((1 + b) * (2 + b) ** 2); g = b / (2 + b); e = b * (3 + b) / ((1 + b) * (2 + b)); h = b / ((1 + b) * (2 + b)); k = b / (1 + b)
    return a, g, e, h, k

def lcm(*xs):
    out = 1
    for x in xs: out = out * x // math.gcd(out, x)
    return out

def D2(beta):
    a, g, e, h, k = thresholds(beta); return lcm(h.denominator, (1 - k).denominator)

def Lper(beta):
    return lcm(*[t.denominator for t in thresholds(beta)])

def pi_sigma(n, beta):
    P = params(n, beta); b = P['beta']; d1, d2 = P['d1'], P['d2']
    sigma = (2 * b * d2 + 2 * d1 - b) / (2 + 2 * b); theta = 2 * d2 - 1 - sigma; pi = b * (n - theta) / (2 + b)
    return pi, sigma

def e2(n, beta):
    P = params(n, beta); return lcm(P['phi'].denominator, P['psi'].denominator)

def e1(n, beta):
    P = params(n, beta)
    if P['phi'] == 0 or P['psi'] == 0: return None
    pi, sigma = pi_sigma(n, beta); return lcm(pi.denominator, sigma.denominator)

if __name__ == '__main__':
    for beta in (Fr(1, 2), Fr(1), Fr(2), Fr(3), Fr(4)):
        d2p, L = D2(beta), Lper(beta); start = math.ceil(n1(beta))
        base = start + (-(start - 0)) % L   # first n >= start with n = 0 mod L
        e2row = {r: e2(base + r if base + r >= start else base + r + L, beta) for r in range(d2p)}
        # e2 depends on n mod D2: use n with n mod D2 = r
        e2row = {}
        for nn in range(start, start + d2p):
            e2row[nn % d2p] = e2(nn, beta)
        e1row = {}
        for nn in range(start, start + L):
            e1row[nn % L] = e1(nn, beta)
        # periodicity checks over two more periods
        ok = all(e2(nn, beta) == e2row[nn % d2p] for nn in range(start, start + 3 * L)) and \
             all(e1(nn, beta) == e1row[nn % L] for nn in range(start, start + 3 * L))
        print(f"beta={beta}: D2={d2p}, L={L}, n1={float(n1(beta)):.2f}, periodic={ok}")
        print("  e2 by n mod D2:", [e2row[r] for r in range(d2p)])
        vals = [e1row[r] for r in range(L)]
        print("  e1 by n mod L (None: phi or psi = 0):", vals)
        print("  distinct e1:", sorted({v for v in vals if v}), " max e2:", max(e2row.values()))
