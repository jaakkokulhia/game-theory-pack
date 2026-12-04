"""Item 1: exact largest loss of the averaged strategy with cut k (hands 1..k bluff).
Brute force (best reply hand by hand, exact rationals) against the closed form."""
from fractions import Fraction as Fr
from itertools import accumulate
import math, sys

def loss_brute(S, a, b, k):
    # weights scaled by (a+b): high and pass weights per hand
    wH = [b]*k + [a+b]*(S-k); wP = [a]*k + [0]*(S-k)
    TH, TP = sum(wH), sum(wP)
    cH, cP = [0]+list(accumulate(wH)), [0]+list(accumulate(wP))
    tot = 0
    for t in range(1, S+1):
        LH, LP = cH[t-1], cP[t-1]; GH, GP = TH-cH[t], TP-cP[t]
        vH = a*(GH-LH) - b*TP          # reply: high
        vS = a*(GH-LH) + b*(GP-LP)     # reply: low, then see
        vP = b*TH + b*(GP-LP)          # reply: low, then pass
        tot += min(vH, vS, vP)
    return Fr(-tot, (a+b)*S*S)         # loss = - guaranteed payoff (value 0)

def loss_formula(S, a, b, k):
    # D = a k - (a-b) S ; delta = -D/a = cS - k
    D = a*k - (a-b)*S
    if D >= 0:
        return Fr(a*k*D, (a+b)*S*S)
    # J = #{j in 1..S-k : a(2j-1) < -D}
    J = 0
    while J+1 <= S-k and a*(2*(J+1)-1) < -D:
        J += 1
    # L = [ab k delta + a(a+b) J (delta-J)]/((a+b) S^2), delta = -D/a
    num = Fr(b*k*(-D), 1) + Fr((a+b)*J*(-D - a*J), 1)
    return num / ((a+b)*S*S)

