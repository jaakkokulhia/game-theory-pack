"""Verification program for the complete-information finite war of attrition (Sections 5 to 7).

Game Gamma(V, x, alpha): two players choose times t, s in {0, ..., x}; payoff u(t, s) = V - s if t > s, -t if t < s,
alpha*V - t if t = s; prize V > 0, tie share alpha in [0, 1/2].  Arithmetic is exact (fractions), except in parts of checks 7 and 9.

Checks
 1. Theorem 3 (closed form) against support enumeration of all symmetric equilibria, for small x.
 2. Theorem 3 for larger x: the closed form is an equilibrium, with exactly the stated best replies.
 3. The identity z'Az = -sum_j Z_j^2 - V(1/2 - alpha)|z|^2 on {sum z = 0} behind the uniqueness.
 4. Proposition 9: the pure equilibria, by enumeration of all pure profiles.
 5. Theorem 8: all subgame-perfect equilibria of the dynamic game, by backward recursion over the stage games.
 6. Theorem 10: every support pair carrying a Nash equilibrium (exact linear programming), V > 1.
 7. The stationary limit: the hazard for long horizons against the closed form; the payoffs are only recorded.
 8. Agreement of Theorem 3 with the explicit ESS of Imhof (2005, Theorem 5.2), with rho = (1/2 - alpha) V.
 9. For alpha = 1/2: the hazards at the end of the support for V even and odd (Remark 6).
Writes complete.json; stops with an error if a check fails.
"""
import itertools, json, math, random, sys, time
from fractions import Fraction as F

T0 = time.time()

from woa_complete_core import u, closed_form

def payoffs_against(V, a, x, q):
    """U(t) for t = 0..x against the mixed strategy q (list of x+1 fractions)."""
    return [sum(q[s] * u(V, a, t, s) for s in range(x + 1) if q[s]) for t in range(x + 1)]

def solve(M, b):
    n = len(M); M = [row[:] + [bb] for row, bb in zip(M, b)]
    for c in range(n):
        piv = next((r_ for r_ in range(c, n) if M[r_][c] != 0), None)
        if piv is None: return None
        M[c], M[piv] = M[piv], M[c]
        for r_ in range(n):
            if r_ != c and M[r_][c] != 0:
                fct = M[r_][c] / M[c][c]; M[r_] = [x_ - fct * y_ for x_, y_ in zip(M[r_], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]

def symmetric_by_supports(V, a, x):
    out = []
    for kk in range(1, x + 2):
        for S in itertools.combinations(range(x + 1), kk):
            M = [[F(u(V, a, t, s)) for s in S] + [F(-1)] for t in S] + [[F(1)] * kk + [F(0)]]
            sol = solve(M, [F(0)] * kk + [F(1)])
            if sol is None or any(v <= 0 for v in sol[:kk]): continue
            p = [F(0)] * (x + 1)
            for s, v in zip(S, sol[:kk]): p[s] = v
            U = payoffs_against(V, a, x, p)
            if max(U) == sol[kk]: out.append(p)
    return out

ALPHAS = [F(0), F(1, 4), F(1, 3), F(1, 2)]
res = {}

# ---------------------------------------------------------------- 1. closed form = the only symmetric equilibrium
cnt = 0
for a in ALPHAS:
    for x in range(1, 7):
        for V in sorted(set([F(k, 4) for k in range(1, 4 * (2 * x + 3))] + [F(k, 3) for k in range(1, 3 * (2 * x + 3))])):
            eqs = symmetric_by_supports(V, a, x)
            p, supp, val = closed_form(V, a, x)
            assert len(eqs) == 1 and eqs[0] == p, (a, x, V, eqs, p)
            cnt += 1
res["check1_cases"] = cnt
print("1. closed form is the unique symmetric equilibrium found by support enumeration in", cnt, "games", flush=True)

# ---------------------------------------------------------------- 2. closed form for larger x
cnt = 0; ties_extra = 0
for a in ALPHAS:
    for x in list(range(1, 41)) + [60, 80]:
        for V in [F(k, 4) for k in range(1, 4 * 2 * x + 9, 3)] + [F(1), F(2), F(7, 2), F(10)]:
            p, supp, val = closed_form(V, a, x)
            assert sum(p) == 1 and all(v >= 0 for v in p)
            assert [t for t in range(x + 1) if p[t] > 0] == supp
            U = payoffs_against(V, a, x, p)
            best = max(U); assert best == val, (a, x, V)
            arg = [t for t in range(x + 1) if U[t] == best]
            if a * V < x:
                k = math.floor(a * V); m = x - 1 - k
                extra = [m + 1] if (a * V == k and k >= 1) else []
                assert arg == sorted(set(supp + extra)), (a, x, V, arg, supp)
                ties_extra += len(extra)
            else:
                assert arg == [x] or (a * V == x and arg == sorted(set([0, x])))
            cnt += 1
res["check2_cases"] = cnt; res["check2_extra_best"] = ties_extra
print("2. closed form verified as an equilibrium with the stated best replies in", cnt, "games", flush=True)

# ---------------------------------------------------------------- 3. the quadratic form
import random
random.seed(7); cnt = 0
for _ in range(3000):
    x = random.randint(1, 25); a = random.choice(ALPHAS); V = F(random.randint(1, 60), random.randint(1, 6))
    z = [random.randint(-9, 9) for _ in range(x)]; z.append(-sum(z))
    q = sum(z[t] * z[s] * u(V, a, t, s) for t in range(x + 1) for s in range(x + 1))
    Z = [sum(z[t] for t in range(j, x + 1)) for j in range(1, x + 1)]
    assert q == -sum(v * v for v in Z) - V * (F(1, 2) - a) * sum(v * v for v in z)
    cnt += 1
res["check3_cases"] = cnt
print("3. quadratic-form identity verified for", cnt, "random vectors", flush=True)

# ---------------------------------------------------------------- 4. pure equilibria
def pure_predicted(V, a, x):
    out = set()
    if a * V >= x: out.add((x, x))
    for t in range(1, x + 1):
        if (t < x and V <= t) or (t == x and a * V <= x):
            out.add((t, 0)); out.add((0, t))
    return out
cnt = 0
for a in ALPHAS:
    for x in range(1, 13):
        for V in [F(k, 4) for k in range(1, 4 * 2 * x + 9)]:
            got = set()
            for t in range(x + 1):
                for s in range(x + 1):
                    if all(u(V, a, t, s) >= u(V, a, tt, s) for tt in range(x + 1)) and \
                       all(u(V, a, s, t) >= u(V, a, ss, t) for ss in range(x + 1)):
                        got.add((t, s))
            assert got == pure_predicted(V, a, x), (a, x, V, got)
            cnt += 1
res["check4_cases"] = cnt
print("4. pure equilibria agree with Proposition 9 in", cnt, "games", flush=True)

# ---------------------------------------------------------------- 5. subgame-perfect equilibria
def stage_equilibria(V, a, w1, w2):
    """Nash equilibria of the stage game: rows/cols Q, S; payoffs (Q,Q)=(aV,aV), (Q,S)=(0,V), (S,Q)=(V,0), (S,S)=(w1,w2).
    Returns (sigma1, sigma2, value1, value2) with sigma = probability of staying.  Requires w1, w2 != 0."""
    assert w1 != 0 and w2 != 0
    def pay(i, s1, s2):
        A = {('Q', 'Q'): (a * V, a * V), ('Q', 'S'): (F(0), V), ('S', 'Q'): (V, F(0)), ('S', 'S'): (w1, w2)}
        return sum(p1 * p2 * A[(c1, c2)][i] for c1, p1 in (('Q', 1 - s1), ('S', s1)) for c2, p2 in (('Q', 1 - s2), ('S', s2)))
    out = []
    for s1 in (F(0), F(1)):
        for s2 in (F(0), F(1)):
            if pay(0, s1, s2) >= max(pay(0, F(0), s2), pay(0, F(1), s2)) and pay(1, s1, s2) >= max(pay(1, s1, F(0)), pay(1, s1, F(1))):
                out.append((s1, s2, pay(0, s1, s2), pay(1, s1, s2)))
    if w1 < 0 and w2 < 0:      # the completely mixed equilibrium
        s2 = (1 - a) * V / ((1 - a) * V - w1); s1 = (1 - a) * V / ((1 - a) * V - w2)
        assert pay(0, F(0), s2) == pay(0, F(1), s2) and pay(1, s1, F(0)) == pay(1, s1, F(1))
        out.append((s1, s2, pay(0, s1, s2), pay(1, s1, s2)))
    return out

def all_spe(V, a, x, limit=10 ** 6):
    """list of (plan, values): plan[tau] = (sigma1, sigma2) at node tau; values at node 0."""
    level = [((), (a * V, a * V))]            # at node x: no move, values relative to the sunk cost
    for tau in range(x - 1, -1, -1):
        new = []
        for plan, (W1, W2) in level:
            for s1, s2, v1, v2 in stage_equilibria(V, a, W1 - 1, W2 - 1):
                new.append((((s1, s2),) + plan, (v1, v2)))
        level = new
        assert len(level) <= limit
    return level

def outcome(plan, x):
    """distribution of the pair of quitting times induced by a plan (exact)."""
    dist = {}; alive = F(1)
    for tau, (s1, s2) in enumerate(plan):
        for c1, p1 in (('Q', 1 - s1), ('S', s1)):
            for c2, p2 in (('Q', 1 - s2), ('S', s2)):
                pr = alive * p1 * p2
                if pr == 0 or (c1, c2) == ('S', 'S'): continue
                key = (tau if c1 == 'Q' else 'later', tau if c2 == 'Q' else 'later')
                dist[key] = dist.get(key, 0) + pr
        alive *= s1 * s2
    if alive: dist[(x, x)] = dist.get((x, x), 0) + alive
    return dist

cnt = 0; counts_small = {}
for a in ALPHAS:
    for x in range(1, 13):
        for V in [F(k, 7) for k in range(8, 7 * (2 * x + 3)) if (a * F(k, 7)).denominator != 1 and k % 7 != 0]:
            if V <= 1: continue
            spes = all_spe(V, a, x)
            m_plus = max(0, x - math.floor(a * V))
            assert len(spes) == 1 + 2 * m_plus, (a, x, V, len(spes))
            p, supp, val = closed_form(V, a, x)
            sym = [s for s in spes if all(s1 == s2 for s1, s2 in s[0])]
            assert len(sym) == 1 and sym[0][1] == (val, val)
            # the behavioural form of Theorem 3
            plan = sym[0][0]; alive = F(1)
            for tau in range(x):
                s = plan[tau][0]
                assert p[tau] == alive * (1 - s), (a, x, V, tau)
                alive *= s
            outs = set()
            for plan_, vals in spes:
                d = outcome(plan_, x)
                outs.add(tuple(sorted((str(k_), v_) for k_, v_ in d.items())))
            assert len(outs) == (3 if m_plus > 0 else 1), (a, x, V, len(outs))
            cnt += 1
res["check5_cases"] = cnt
print("5. subgame-perfect equilibria: 1 + 2 max(0, x - floor(aV)), 3 outcomes (1 if aV > x), in", cnt, "games with V > 1", flush=True)

small = []
for a in (F(0), F(1, 2)):
    for V in (F(1, 3), F(2, 3), F(9, 10)):
        row = [len(all_spe(V, a, x)) for x in range(1, 8)]
        small.append({"alpha": str(a), "V": str(V), "counts": row})
        print("   V < 1: alpha=%s V=%s counts of SPE for x=1..7: %s" % (a, V, row), flush=True)
res["spe_counts_small_V"] = small

# V < 1: every stage game is a chicken game, so there are exactly 3^x subgame-perfect equilibria
for row in small:
    assert row["counts"] == [3 ** x for x in range(1, 8)]

# ---------------------------------------------------------------- 6. all Nash equilibria, by exact linear programming
from check_ne import ne_support_pairs
cnt = 0; rows6 = []
for a in (F(0), F(1, 4), F(1, 2)):
    for x in range(1, 6):
        for V in (F(3, 2), F(7, 3), F(13, 4), F(9, 2), F(23, 3)):
            if (a * V).denominator == 1: continue
            pairs = ne_support_pairs(V, a, x)
            p, supp, val = closed_form(V, a, x)
            for S1, S2 in pairs:
                assert (list(S1) == supp and list(S2) == supp) or (S1 == (0,) and 0 not in S2) or \
                       (S2 == (0,) and 0 not in S1), (a, x, V, S1, S2)
            assert (tuple(supp), tuple(supp)) in pairs
            cnt += 1; rows6.append(len(pairs))
res["check6_cases"] = cnt; res["check6_pairs_max"] = max(rows6)
print("6. every support pair with an equilibrium is the symmetric one or a concession pair, in", cnt, "games", flush=True)
# V < 1: asymmetric mixed equilibria exist
pairs = ne_support_pairs(F(1, 2), F(1, 2), 3)
other = [pq for pq in pairs if pq[0] != (0,) and pq[1] != (0,) and pq[0] != pq[1]]
assert ((0, 1), (0, 2)) in other
res["small_V_example_pairs"] = len(other)
q_ = solve([[F(u(F(1, 2), F(1, 2), t, s_)) for s_ in (0, 2)] + [F(-1)] for t in (0, 1)] + [[F(1), F(1), F(0)]], [F(0), F(0), F(1)])
p_ = solve([[F(u(F(1, 2), F(1, 2), t, s_)) for s_ in (0, 1)] + [F(-1)] for t in (0, 2)] + [[F(1), F(1), F(0)]], [F(0), F(0), F(1)])
pp_ = [p_[0], p_[1], F(0), F(0)]; qq_ = [q_[0], F(0), q_[1], F(0)]
U1_ = payoffs_against(F(1, 2), F(1, 2), 3, qq_); U2_ = payoffs_against(F(1, 2), F(1, 2), 3, pp_)
assert min(p_[:2] + q_[:2]) > 0 and max(U1_) == U1_[0] == U1_[1] and max(U2_) == U2_[0] == U2_[2]
res["small_V_example"] = {"p": [str(v) for v in p_[:2]], "q": [str(v) for v in q_[:2]], "u1": str(q_[2]), "u2": str(p_[2])}
print("   V = 1/2, x = 3: %d asymmetric support pairs, e.g. p on {0,1} = %s, q on {0,2} = %s"
      % (len(other), [str(v) for v in p_[:2]], [str(v) for v in q_[:2]]), flush=True)

# ---------------------------------------------------------------- 7. stationary limit
# lambda = 1 - h is the fixed point in (0,1) of phi(r) = (1-a)V/((1-2a)V + 1 + aV r); the backward recursion of
# Theorem 3 converges to it; checked in floating point with 10^6 steps
lim = []
for a in ALPHAS:
    for V in (F(1, 2), F(1), F(3), F(10), F(100)):
        Vf, af = float(V), float(a)
        h = 2 / ((Vf + 1) + math.sqrt((Vf + 1) ** 2 - 4 * af * Vf)); lam = 1 - h
        phi = lambda r: (1 - af) * Vf / ((1 - 2 * af) * Vf + 1 + af * Vf * r)
        assert abs(phi(lam) - lam) < 1e-14
        k = math.floor(af * Vf); f = af * Vf - k
        r = (1 - af) * Vf / ((1 - af) * Vf + 1 - f)
        for _ in range(10 ** 6): r = phi(r)
        assert abs(r - lam) < 1e-12, (a, V, r, lam)
        p, supp, val = closed_form(V, a, 60)
        lim.append({"alpha": str(a), "V": str(V), "hazard": h, "payoff": af * Vf * h,
                    "x60_hazard": float(p[0]), "x60_payoff": float(val)})
res["limit"] = lim
print("7. stationary hazard 2/(V+1+sqrt((V+1)^2-4aV)) confirmed", flush=True)

# ---------------------------------------------------------------- 8. Imhof (2005), Theorem 5.2
def imhof_ess(v, rho, n):
    """ESS of Imhof (2005, Theorem 5.2) for the matrix with entries v - k (j > k), v/2 - k - rho (j = k), -j (j < k),
    0 <= rho < v/2, strategies 0..n.  The numbers w_j = (-i g)^j U_j(-i(2 rho + 1)/(2 g)), g^2 = v^2/4 - rho^2, U_j the
    Chebyshev polynomials of the second kind, are computed from w_{j+1} = -(2 rho + 1) w_j + g^2 w_{j-1}, w_{-1} = 0, w_0 = 1."""
    if v >= 2 * n + 2 * rho:
        return [F(0)] * n + [F(1)]
    cands = [s for s in range(n) if n - 1 + rho <= v / 2 + s < n + rho]
    assert len(cands) == 1
    s = cands[0]; g2 = v * v / 4 - rho * rho
    w = {-1: F(0), 0: F(1)}
    for j in range(s + 2):
        w[j + 1] = -(2 * rho + 1) * w[j] + g2 * w[j - 1]
    c = -w[s + 2] + (n - s - 1 - 2 * rho) * w[s + 1] + (2 * rho * (n - s - 1) + g2) * w[s] - (n - s - 1) * g2 * w[s - 1]
    b = -v / 2 - rho; p = [F(0)] * (n + 1)
    for j in range(s + 1):
        p[j] = b ** j * (w[s - j + 1] + (s + 1 - n + v / 2 + rho) * w[s - j] + (s + 1 - n) * (v / 2 + rho) * w[s - j - 1]) / c
    p[n] = b ** (s + 1) / c
    return p

cnt = 0
for a in ALPHAS[1:]:
    for x in list(range(1, 41)) + [60, 80]:
        for V in [F(k, 4) for k in range(1, 4 * 2 * x + 9, 3)] + [F(1), F(2), F(7, 2), F(10)]:
            assert imhof_ess(V, (F(1, 2) - a) * V, x) == closed_form(V, a, x)[0], (a, x, V)
            cnt += 1
res["check8_cases"] = cnt
print("8. Theorem 3 agrees with Imhof's Theorem 5.2 (rho = (1/2 - alpha)V) in", cnt, "games", flush=True)

# ---------------------------------------------------------------- 9. alpha = 1/2: hazards at the end of the support
cnt = 0; PAR_V = (2, 201)
for V in range(PAR_V[0], PAR_V[1] + 1):
    V = F(V); a = F(1, 2); x = int(2 * V)
    k = math.floor(a * V); m = x - 1 - k
    r = [None] * (m + 1); r[m] = (1 - a) * V / ((1 - a) * V + 1 - (a * V - k))
    for t in range(m - 1, -1, -1):
        r[t] = (1 - a) * V / ((1 - 2 * a) * V + 1 + a * V * r[t + 1])
    Vf = float(V); h = 2 / (Vf + 1 + math.sqrt((Vf + 1) ** 2 - 2 * Vf))
    Q = lambda q: a * V * q * q + ((1 - 2 * a) * V + 1) * q - (1 - a) * V   # increasing on (0, 1), zero at 1 - h
    if V.numerator % 2 == 0:
        assert 1 - r[m] == 2 / (V + 2) and 1 - r[m - 1] == 4 / (V * V + 2 * V + 4) and Q(r[m]) < 0
    else:
        assert 1 - r[m] == 1 / (V + 1) and Q(r[m]) > 0 and 0 < h - 1 / (Vf + 1) < h / (2 * Vf + 1)
    sg = [Q(r[t]) for t in range(m, -1, -1)]
    assert all(s1 * s2 < 0 for s1, s2 in zip(sg, sg[1:]))      # exact: the hazards alternate about h
    cnt += 1
res["check9_cases"] = cnt; res["check9_V_range"] = list(PAR_V)
print("9. alpha = 1/2: hazards at the end of the support as stated, alternating about h, for", cnt, "prizes", flush=True)

# ---------------------------------------------------------------- table and figure data
tab = []
for V in (F(1, 2), F(3, 2), F(3), F(7), F(15), F(25)):
    for a in (F(0), F(1, 2)):
        x = 10
        p, supp, val = closed_form(V, a, x)
        tab.append({"V": str(V), "alpha": str(a), "x": x, "support": supp, "p0": float(p[0]), "px": float(p[x]),
                    "payoff": float(val), "mean": float(sum(t * p[t] for t in range(x + 1)))})
res["table"] = tab
fig = {}
for a in (F(0), F(1, 2)):
    p, supp, val = closed_form(F(9), a, 30)
    fig[str(a)] = [float(v) for v in p]
res["figure"] = {"V": 9, "x": 30, "p": fig}
res["seconds"] = round(time.time() - T0, 1)
json.dump(res, open("complete.json", "w"), indent=1)
print("all checks passed in %.1f s" % res["seconds"])
