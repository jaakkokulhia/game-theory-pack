"""Kuhn poker with n cards and a bet of beta chips (notation of Kulhia and Kuikanmaki 2026, [K1]).

P1's strategy: per card c, (B, K, F) = probabilities of betting, checking and calling, checking and
folding. P2's strategy: per card d, gamma (call a bet), eta (bet after a check).
All evaluations are exact (Fractions)."""
from fractions import Fraction as Fr
import math, itertools
import numpy as np
import scipy.sparse as sp
from kuhn import solve_highs, sgn

def params(n, beta):
    beta = Fr(beta); m = n - 1; D = (1 + beta) * (2 + beta)
    lam = 2 * m / (2 + beta); mu = beta * m / D; nu = m / (1 + beta)
    fl = lambda x: x.numerator // x.denominator
    phi, psi, chi = mu - fl(mu), nu - fl(nu), lam - fl(lam)
    d0, d1, d2 = n - fl(lam), fl(mu) + 1, n - fl(nu)
    return dict(beta=beta, m=m, D=D, lam=lam, mu=mu, nu=nu, phi=phi, psi=psi, chi=chi, d0=d0, d1=d1, d2=d2,
                M=d2 - d1 - 1, T=n - d2)

def n0(beta):
    beta = Fr(beta); return max(4 + beta + 2 / beta, 3 + 3 * beta / 2 + beta ** 2 / 4)

def n1(beta):
    beta = Fr(beta); return max(n0(beta), (1 + beta) * (2 + beta) ** 2 / beta ** 2 + (beta + 4) / 2)

def value_sum(n, beta):
    """n(n-1)V(n) by Theorem 2 of [K1] (valid for n >= n0)."""
    P = params(n, beta); b = P['beta']
    return (-b * (n - 1) * (b * n + 2) / ((1 + b) * (2 + b) ** 2) + P['phi'] * (1 - P['phi'])
            + b * P['psi'] * (1 - P['psi']))

def y_n(n, beta):
    P = params(n, beta)
    gam = {d: Fr(0) for d in range(1, n + 1)}; eta = {d: Fr(0) for d in range(1, n + 1)}
    for d in range(1, n + 1):
        if d > P['d0']: gam[d] = Fr(1)
        elif d == P['d0']: gam[d] = P['chi']
        if d < P['d1'] or d > P['d2']: eta[d] = Fr(1)
    eta[P['d1']] += P['phi']; eta[P['d2']] += P['psi']
    return gam, eta

def x_n(n, beta):
    P = params(n, beta); b = P['beta']; d1, d2 = P['d1'], P['d2']
    sigma = (2 * b * d2 + 2 * d1 - b) / (2 + 2 * b); theta = 2 * d2 - 1 - sigma; pi = b * (n - theta) / (2 + b)
    def part(lo, hi, a, z):   # length of [lo,hi] intersect [a,z]
        return max(Fr(0), min(hi, z) - max(lo, a))
    plan = {}
    for c in range(1, n + 1):
        lo, hi = Fr(c - 1), Fr(c)
        Bc = part(lo, hi, Fr(0), pi) + part(lo, hi, theta, Fr(n))
        Fc = part(lo, hi, pi, sigma); Kc = part(lo, hi, sigma, theta)
        plan[c] = (Bc, Kc, Fc)
    return plan

def p1_guarantee_sum(n, beta, plan):
    """n(n-1) x guarantee of P1's plan {c: (B,K,F)} (P2 replies best, card by card)."""
    b = Fr(beta); tot = Fr(0)
    for d in range(1, n + 1):
        fold = call = chk = bet = Fr(0)
        for c in range(1, n + 1):
            if c == d: continue
            B, K, F = plan[c]; g = sgn(c - d)
            fold += B; call += (1 + b) * g * B
            chk += g * (K + F); bet += (1 + b) * g * K - F
        tot += min(fold, call) + min(chk, bet)
    return tot

def p2_guarantee_sum(n, beta, gam, eta):
    """n(n-1) x the most P1 can win against (gam, eta): sum over c of max(W_B, W_K, W_F) ([K1] Lemma 1)."""
    b = Fr(beta); tot = Fr(0)
    for c in range(1, n + 1):
        gm = sum(gam[d] for d in range(1, c)); gp = sum(gam[d] for d in range(c + 1, n + 1))
        em = sum(eta[d] for d in range(1, c)); ep = sum(eta[d] for d in range(c + 1, n + 1))
        WB = (n - 1) + b * gm - (2 + b) * gp
        WK = (2 * c - n - 1) + b * (em - ep)
        WF = (2 * c - n - 1) - 2 * em
        tot += max(WB, WK, WF)
    return tot

def deal_payoff(c, d, s, t, gam, eta, beta):
    """Independent evaluator from the rules: one deal, behavioural probabilities."""
    b = Fr(beta); win = 1 if c > d else -1
    after_bet = gam * (1 + b) * win + (1 - gam) * 1
    after_check = (1 - eta) * win + eta * (t * (1 + b) * win + (1 - t) * (-1))
    return s * after_bet + (1 - s) * after_check

def p1_guarantee_tree(n, beta, beh):
    tot = Fr(0)
    for d in range(1, n + 1):
        tot += min(sum(deal_payoff(c, d, beh[c][0], beh[c][1], g, e, beta) for c in range(1, n + 1) if c != d)
                   for g, e in itertools.product((0, 1), repeat=2))
    return tot

def beh_from_plan(plan):
    return {c: (B, (K / (1 - B)) if B < 1 else Fr(0)) for c, (B, K, F) in plan.items()}

# ---------------- integer programmes with a general bet ----------------
def p2_Vk_sum(n, beta, k, time_limit=600):
    """min over P2 strategies with probabilities in (1/k)Z of n(n-1) x P1's best-reply payoff.
    Variables: i_d, j_d in [0,k] (gamma = i/k, eta = j/k), w_c. Scaled by q*k (beta = p/q)."""
    b = Fr(beta); p, q = b.numerator, b.denominator
    ncol = 3 * n; rows, cols, vals, rlo, rhi = [], [], [], [], []; r = 0; BIG = 1e12
    for c in range(1, n + 1):
        wi = 2 * n + c - 1
        # q*k*w_c >= q*k*const + sum coef*numerators (coef scaled by q)
        # W_B = (n-1) + b*sum_{d<c} gam - (2+b) sum_{d>c} gam
        rows.append(r); cols.append(wi); vals.append(q * k)
        for d in range(1, n + 1):
            if d == c: continue
            rows.append(r); cols.append(d - 1); vals.append(-(p if d < c else -(2 * q + p)))
        rlo.append(q * k * (n - 1)); rhi.append(BIG); r += 1
        # W_K = (2c-n-1) + b*(sum_{d<c} eta - sum_{d>c} eta)
        rows.append(r); cols.append(wi); vals.append(q * k)
        for d in range(1, n + 1):
            if d == c: continue
            rows.append(r); cols.append(n + d - 1); vals.append(-(p if d < c else -p))
        rlo.append(q * k * (2 * c - n - 1)); rhi.append(BIG); r += 1
        # W_F = (2c-n-1) - 2 sum_{d<c} eta
        rows.append(r); cols.append(wi); vals.append(q * k)
        for d in range(1, c):
            rows.append(r); cols.append(n + d - 1); vals.append(2 * q)
        rlo.append(q * k * (2 * c - n - 1)); rhi.append(BIG); r += 1
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, ncol))
    cost = np.zeros(ncol); cost[2 * n:] = 1.0
    clo = np.concatenate([np.zeros(2 * n), -BIG * np.ones(n)]); chi_ = np.concatenate([k * np.ones(2 * n), BIG * np.ones(n)])
    res = solve_highs(cost, A, rlo, rhi, clo, chi_, [1] * (2 * n) + [0] * n, maximize=False,
                      abs_gap=0.5 / (q * k), time_limit=time_limit)
    x = np.round(res['x']).astype(int)
    gam = {d: Fr(int(x[d - 1]), k) for d in range(1, n + 1)}; eta = {d: Fr(int(x[n + d - 1]), k) for d in range(1, n + 1)}
    return p2_guarantee_sum(n, beta, gam, eta), (gam, eta), res['status']

def p1_feasible_k(n, beta, k, time_limit=900):
    """Is there a P1 strategy with behavioural probabilities in (1/k)Z guaranteeing V(n)?
    Full integer programme (one-hot over each card's grid behaviours). Returns (status, plan)."""
    b = Fr(beta); p, q = b.numerator, b.denominator
    behs = [(Fr(i, k), Fr(j, k)) for i in range(k + 1) for j in ([0] if i == k else range(k + 1))]
    plans = [(s, (1 - s) * t, (1 - s) * (1 - t)) for s, t in behs]
    nk = len(behs); Z = n * nk; ncol = Z + 2 * n
    S = q * k * k   # scale: payoffs*(q) and plans*(k^2) are integers
    rows, cols, vals, rlo, rhi = [], [], [], [], []; r = 0; BIG = 1e12
    for d in range(1, n + 1):
        ui, vi = Z + d - 1, Z + n + d - 1
        coef = [dict(), dict(), dict(), dict()]
        for c in range(1, n + 1):
            if c == d: continue
            g = sgn(c - d)
            for o, (B, K, F) in enumerate(plans):
                j = (c - 1) * nk + o
                for qq, val in enumerate((B, (1 + b) * g * B, g * (K + F), (1 + b) * g * K - F)):
                    coef[qq][j] = coef[qq].get(j, 0) + val
        for qq in range(4):
            var = ui if qq < 2 else vi
            rows.append(r); cols.append(var); vals.append(1.0)
            for j, a in coef[qq].items():
                if a != 0: rows.append(r); cols.append(j); vals.append(-float(a * S))
            rlo.append(-BIG); rhi.append(0.0); r += 1
    target = value_sum(n, beta) * S
    rows += [r] * (2 * n); cols += list(range(Z, Z + 2 * n)); vals += [1.0] * (2 * n)
    rlo.append(float(target) - 1e-6); rhi.append(BIG); r += 1
    for c in range(n):
        for o in range(nk): rows.append(r); cols.append(c * nk + o); vals.append(1.0)
        rlo.append(1); rhi.append(1); r += 1
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, ncol))
    res = solve_highs(np.zeros(ncol), A, rlo, rhi, np.concatenate([np.zeros(Z), -BIG * np.ones(2 * n)]),
                      np.concatenate([np.ones(Z), BIG * np.ones(2 * n)]), [1] * Z + [0] * (2 * n),
                      maximize=True, time_limit=time_limit)
    if res['status'] == 'Optimal':
        plan = {c + 1: plans[int(np.argmax(res['x'][c * nk:(c + 1) * nk]))] for c in range(n)}
        return res['status'], plan
    return res['status'], None
