"""Block strategies of both players for n = 18m + r (from the structure of the solutions):
P2 (y): calls a bet with her highest 2(n-1)/3 cards; after a check bets with her lowest
(n-1)/6 and highest (n-1)/2 cards; a fractional count gives the next card that fraction.
P1 (x): bets with 1..P-1; card P bets w.p. a else checks and folds; checks and folds with
P+1..F-1; card F checks and calls w.p. b else folds; checks and calls F+1..Q-1; card Q bets
w.p. c else checks and calls; bets above Q."""
import math
from fractions import Fraction as Fr

TABLE = {  # r: (P, F, Q) as (coef of m, const), and (a, b, c)
 0: ((2,0),(6,1),(12,1), Fr(3,4),Fr(3,4),Fr(1,4)),
 1: ((2,0),(6,1),(12,1), Fr(1),Fr(0),Fr(0)),
 2: ((2,1),(6,2),(12,2), Fr(1,12),Fr(3,4),Fr(1,4)),
 3: ((2,0),(6,2),(12,3), Fr(1),Fr(1,3),Fr(0)),
 4: ((2,1),(6,2),(12,4), Fr(1,4),Fr(1,4),Fr(3,4)),
 5: ((2,1),(6,2),(12,4), Fr(1,3),Fr(0),Fr(0)),
 6: ((2,1),(6,3),(12,5), Fr(5,12),Fr(3,4),Fr(1,4)),
 7: ((2,1),(6,3),(12,5), Fr(2,3),Fr(0),Fr(0)),
 8: ((2,1),(6,4),(12,6), Fr(3,4),Fr(3,4),Fr(1,4)),
 9: ((2,1),(6,4),(12,6), Fr(1),Fr(2,3),Fr(0)),
10: ((2,1),(6,4),(12,8), Fr(11,12),Fr(1,4),Fr(3,4)),
11: ((2,1),(6,4),(12,8), Fr(1),Fr(0),Fr(0)),
12: ((2,2),(6,5),(12,9), Fr(1,12),Fr(3,4),Fr(1,4)),
13: ((2,1),(6,5),(12,10), Fr(1),Fr(0),Fr(0)),
14: ((2,2),(6,6),(12,10), Fr(5,12),Fr(3,4),Fr(1,4)),
15: ((2,2),(6,6),(12,10), Fr(2,3),Fr(2,3),Fr(0)),
16: ((2,2),(6,6),(12,12), Fr(7,12),Fr(1,4),Fr(3,4)),
17: ((2,2),(6,6),(12,12), Fr(2,3),Fr(0),Fr(0)),
}

def kappa(n):
    return [Fr(1,2), Fr(1,9), Fr(1,2), Fr(1,3), Fr(11,18), Fr(1,3)][n % 6]

def Vstar(n):
    return (kappa(n) - Fr(n*(n+1), 18)) / (n*(n-1))

def x_block(n):
    """P1's block strategy as realisation plans {c: (B, CC, CF)}."""
    m, r = divmod(n, 18)
    (pa, pb), (fa, fb), (qa, qb), a, b, c = TABLE[r]
    P, F, Q = pa*m+pb, fa*m+fb, qa*m+qb
    plan = {}
    for card in range(1, n+1):
        if card < P: plan[card] = (Fr(1), Fr(0), Fr(0))
        elif card == P: plan[card] = (a, Fr(0), 1-a)
        elif card < F: plan[card] = (Fr(0), Fr(0), Fr(1))
        elif card == F: plan[card] = (Fr(0), b, 1-b)
        elif card < Q: plan[card] = (Fr(0), Fr(1), Fr(0))
        elif card == Q: plan[card] = (c, 1-c, Fr(0))
        else: plan[card] = (Fr(1), Fr(0), Fr(0))
    return plan

def y_block(n):
    """P2's block strategy: dicts gamma (call), beta (bet after check)."""
    gam = {d: Fr(0) for d in range(1, n+1)}; bet = {d: Fr(0) for d in range(1, n+1)}
    C = Fr(2*(n-1), 3); fC = math.floor(C)
    for d in range(n-fC+1, n+1): gam[d] = Fr(1)
    if C - fC: gam[n-fC] = C - fC
    L = Fr(n-1, 6); fL = math.floor(L)
    for d in range(1, fL+1): bet[d] = Fr(1)
    if L - fL: bet[fL+1] += L - fL
    H = Fr(n-1, 2); fH = math.floor(H)
    for d in range(n-fH+1, n+1): bet[d] = Fr(1)
    if H - fH: bet[n-fH] += H - fH
    return gam, bet
