"""Exact check, for the bet 1 and n = 4, 5, 6, of the conclusions of Lemma 14 of [K1] (stated there for mu >= 1)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from kuhn_beta import params, y_n

def W(n, beta, c, gam, eta):
    b = Fr(beta)
    gm = sum(gam[d] for d in range(1, c)); gp = sum(gam[d] for d in range(c + 1, n + 1))
    em = sum(eta[d] for d in range(1, c)); ep = sum(eta[d] for d in range(c + 1, n + 1))
    return (n - 1) + b * gm - (2 + b) * gp, (2 * c - n - 1) + b * (em - ep), (2 * c - n - 1) - 2 * em

def his_holds(n, beta=1):
    P = params(n, beta); b = P['beta']; d0, d1, d2 = P['d0'], P['d1'], P['d2']
    gam, eta = y_n(n, beta); ok = d1 < d0 < d2
    for c in range(1, n + 1):
        WB, WK, WF = W(n, beta, c, gam, eta)
        if c <= d1:
            ok &= WB == WF == 1 - n
            ok &= (WK < WF) if c < d1 else (WK - WF == -(2 + b) * P['phi'])
        elif c < d2:
            ok &= WK == WF > WB
        elif c == d2:
            ok &= (WK - WF == b * P['psi']) and WK > WB
        else:
            ok &= WB == WK > WF
    return ok

if __name__ == '__main__':
    for n in range(3, 13):
        print(n, his_holds(n))

def xn_facts(n, beta=1):
    """x_n optimal, pi < d1 <= sigma <= d2 - 1, d0 <= theta (the facts of Lemma 15 of [K1] used in the paper)"""
    from kuhn_beta import x_n, value_sum, p1_guarantee_sum
    from periods import pi_sigma
    P = params(n, beta); pi, sigma = pi_sigma(n, beta); theta = 2 * P['d2'] - 1 - sigma
    return (p1_guarantee_sum(n, beta, x_n(n, beta)) == value_sum(n, beta)
            and pi < P['d1'] <= sigma <= P['d2'] - 1 and P['d0'] <= theta)

if __name__ == '__main__':
    for n in (4, 6):
        assert his_holds(n) and xn_facts(n), n
    print('n = 4, 6: conclusions of Lemma 14 of [K1], x_n optimal and its inequalities: all hold')
