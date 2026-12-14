"""
n-card Kuhn poker (Kuhn 1950, generalised as in 'The Price of Precision', Section 6).

Each player antes 1 and gets one of n cards (no ties). P1 checks or bets 1.
After a check P2 checks (showdown, pot 2) or bets 1, and P1 then folds or calls.
After a bet P2 folds or calls. Values are for P1, in chips per deal, averaged over
the n(n-1) ordered deals. Cards are numbered 1..n from the lowest.

P1's play with card c is summarised by a realisation plan (B, CC, CF):
probabilities of bet, check-then-call, check-then-fold (summing to 1).
A behavioural strategy (s, t) = (P(bet), P(call | check, bet)) gives
B = s, CC = (1-s) t, CF = (1-s)(1-t).

P2's play with card d: gamma = P(call | bet), beta = P(bet | check).
"""
from fractions import Fraction as Fr
import itertools
import numpy as np
import scipy.sparse as sp
import highspy


def sgn(x):
    return (x > 0) - (x < 0)


# ---------------------------------------------------------------------------
# exact evaluation from the derived formulas (sums over the n(n-1) deals)
# ---------------------------------------------------------------------------
def p1_guarantee_sum(n, plan):
    """plan: dict c -> (B, CC, CF). Returns n(n-1) * guarantee of P1 (P2 replies best)."""
    tot = 0
    for d in range(1, n + 1):
        fold = call = chk = bet = 0
        for c in range(1, n + 1):
            if c == d:
                continue
            B, CC, CF = plan[c]
            g = sgn(c - d)
            fold += B
            call += 2 * g * B
            chk += g * (CC + CF)
            bet += 2 * g * CC - CF
        tot += min(fold, call) + min(chk, bet)
    return tot


def p2_guarantee_sum(n, gam, bet):
    """gam, bet: dict d -> prob. Returns n(n-1) * (P1's best-reply payoff) vs P2."""
    tot = 0
    for c in range(1, n + 1):
        Gm = sum(gam[d] for d in range(1, c))
        Gp = sum(gam[d] for d in range(c + 1, n + 1))
        bm = sum(bet[d] for d in range(1, c))
        bp = sum(bet[d] for d in range(c + 1, n + 1))
        v_bet = (n - 1) + Gm - 3 * Gp
        v_cc = (2 * c - n - 1) + bm - bp
        v_cf = (2 * c - n - 1) - 2 * bm
        tot += max(v_bet, v_cc, v_cf)
    return tot


def plan_from_behaviour(s, t):
    return (s, (1 - s) * t, (1 - s) * (1 - t))


# ---------------------------------------------------------------------------
# independent evaluator, written from the rules (tree walk per deal)
# ---------------------------------------------------------------------------
def deal_payoff(c, d, s, t, gam, bt):
    """P1's expected payoff in one deal: P1 card c, P2 card d, behavioural probs."""
    win = 1 if c > d else -1
    after_bet = gam * (2 * win) + (1 - gam) * 1          # P2 calls / folds
    after_check = (1 - bt) * win + bt * (t * (2 * win) + (1 - t) * (-1))
    return s * after_bet + (1 - s) * after_check


def p1_guarantee_tree(n, beh):
    """beh: dict c -> (s, t). P2 best reply found by trying all 4 pure choices per card
    (her two information sets with card d lie on disjoint branches)."""
    tot = 0
    for d in range(1, n + 1):
        best = None
        for g, b in itertools.product((0, 1), repeat=2):
            v = sum(deal_payoff(c, d, beh[c][0], beh[c][1], g, b)
                    for c in range(1, n + 1) if c != d)
            best = v if best is None else min(best, v)
        tot += best
    return Fr(tot) / (n * (n - 1)) if isinstance(tot, (int, Fr)) else tot / (n * (n - 1))


# ---------------------------------------------------------------------------
# HiGHS wrapper
# ---------------------------------------------------------------------------
def solve_highs(c, A, rlo, rhi, clo, chi, integ, maximize=True, abs_gap=None,
                time_limit=None, threads=None, quiet=True, rel_gap=0.0):
    """Generic (MI)LP via highspy. A: scipy sparse (rows x cols). Returns dict."""
    A = sp.csc_matrix(A)
    h = highspy.Highs()
    if quiet:
        h.setOptionValue('output_flag', False)
    lp = highspy.HighsLp()
    lp.num_col_ = A.shape[1]
    lp.num_row_ = A.shape[0]
    lp.col_cost_ = np.asarray(c, dtype=float)
    lp.col_lower_ = np.asarray(clo, dtype=float)
    lp.col_upper_ = np.asarray(chi, dtype=float)
    lp.row_lower_ = np.asarray(rlo, dtype=float)
    lp.row_upper_ = np.asarray(rhi, dtype=float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr
    lp.a_matrix_.index_ = A.indices
    lp.a_matrix_.value_ = A.data.astype(float)
    lp.a_matrix_.num_col_ = A.shape[1]
    lp.a_matrix_.num_row_ = A.shape[0]
    if integ is not None and any(integ):
        lp.integrality_ = [highspy.HighsVarType.kInteger if i else highspy.HighsVarType.kContinuous
                           for i in integ]
    lp.sense_ = highspy.ObjSense.kMaximize if maximize else highspy.ObjSense.kMinimize
    h.passModel(lp)
    h.setOptionValue('mip_rel_gap', rel_gap)
    if abs_gap is not None:
        h.setOptionValue('mip_abs_gap', abs_gap)
    if time_limit is not None:
        h.setOptionValue('time_limit', float(time_limit))
    if threads is not None:
        h.setOptionValue('threads', threads)
    h.run()
    status = h.modelStatusToString(h.getModelStatus())
    info = h.getInfo()
    sol = h.getSolution()
    out = dict(status=status, obj=info.objective_function_value,
               x=np.array(sol.col_value))
    try:
        out['bound'] = info.mip_dual_bound
    except Exception:
        out['bound'] = None
    return out


# ---------------------------------------------------------------------------
# P1: mixed value (LP) and restricted strategies (MILP over per-card option lists)
# ---------------------------------------------------------------------------
def p1_model(n, options):
    """options: list (length n, card 1..n) of lists of (B, CC, CF) numbers.
    Variables: z (one-hot per card), u_d, v_d. Objective: sum(u+v) = n(n-1)*guarantee."""
    nz = [len(o) for o in options]
    off = np.concatenate([[0], np.cumsum(nz)])
    Z = off[-1]
    ncol = Z + 2 * n
    rows, cols, vals = [], [], []
    rlo, rhi = [], []
    r = 0
    big = 1e9
    for d in range(1, n + 1):
        ui, vi = Z + (d - 1), Z + n + (d - 1)
        coef = [dict(), dict(), dict(), dict()]
        for c in range(1, n + 1):
            if c == d:
                continue
            g = sgn(c - d)
            for o, (B, CC, CF) in enumerate(options[c - 1]):
                j = off[c - 1] + o
                coef[0][j] = coef[0].get(j, 0) + B
                coef[1][j] = coef[1].get(j, 0) + 2 * g * B
                coef[2][j] = coef[2].get(j, 0) + g * (CC + CF)
                coef[3][j] = coef[3].get(j, 0) + 2 * g * CC - CF
        for q in range(4):
            var = ui if q < 2 else vi
            rows.append(r); cols.append(var); vals.append(1.0)
            for j, a in coef[q].items():
                if a != 0:
                    rows.append(r); cols.append(j); vals.append(-float(a))
            rlo.append(-big); rhi.append(0.0)
            r += 1
    for c in range(1, n + 1):
        for o in range(nz[c - 1]):
            rows.append(r); cols.append(off[c - 1] + o); vals.append(1.0)
        rlo.append(1.0); rhi.append(1.0)
        r += 1
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, ncol))
    cost = np.zeros(ncol); cost[Z:] = 1.0
    clo = np.concatenate([np.zeros(Z), -big * np.ones(2 * n)])
    chi = np.concatenate([np.ones(Z), big * np.ones(2 * n)])
    return A, rlo, rhi, cost, clo, chi, off, Z


def p1_solve(n, options, integer=True, min_obj=None, **kw):
    A, rlo, rhi, cost, clo, chi, off, Z = p1_model(n, options)
    if min_obj is not None:            # feasibility: require sum(u+v) >= min_obj
        A = sp.vstack([A, sp.csr_matrix(cost.reshape(1, -1))])
        rlo = list(rlo) + [min_obj]; rhi = list(rhi) + [1e9]
    integ = [1] * Z + [0] * (2 * n) if integer else None
    res = solve_highs(cost, A, rlo, rhi, clo, chi, integ, maximize=True, **kw)
    if res['x'] is not None and len(res['x']) == len(cost):
        choice = []
        for c in range(n):
            zc = res['x'][off[c]:off[c + 1]]
            choice.append(int(np.argmax(zc)))
        res['choice'] = choice
        res['weights'] = [res['x'][off[c]:off[c + 1]] for c in range(n)]
    return res


def simplex_corners():
    return [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def p1_mixed_value(n):
    """V* via the LP over realisation plans (options = simplex corners, relaxed)."""
    res = p1_solve(n, [simplex_corners()] * n, integer=False)
    return res['obj'] / (n * (n - 1)), res


def grid_options(k):
    """Behavioural probabilities in multiples of 1/k at both P1 decisions.
    Returns list of (s_num, t_num) and plans scaled by k^2 (integers)."""
    beh, plans = [], []
    for i in range(k + 1):
        js = [0] if i == k else range(k + 1)
        for j in js:
            beh.append((Fr(i, k), Fr(j, k)))
            plans.append((i * k, (k - i) * j, (k - i) * (k - j)))
    return beh, plans


def p1_V_k(n, k, **kw):
    """Best guarantee with k equally likely outcomes at each decision. Exact (Fraction)
    after verification. Returns (value, behaviour dict, solver result)."""
    beh, plans = grid_options(k)
    res = p1_solve(n, [plans] * n, integer=True, abs_gap=0.5, **kw)
    strat = {c + 1: beh[res['choice'][c]] for c in range(n)}
    plan = {c: plan_from_behaviour(*strat[c]) for c in strat}
    val = Fr(p1_guarantee_sum(n, plan), n * (n - 1))
    return val, strat, res


# ---------------------------------------------------------------------------
# P2 side
# ---------------------------------------------------------------------------
def p2_model(n, options):
    """options: per card d, list of (gamma, beta). Variables z (one-hot), w_c (P1's value per card).
    Minimise sum_c w_c with w_c >= value of each P1 action with card c."""
    nz = [len(o) for o in options]
    off = np.concatenate([[0], np.cumsum(nz)])
    Z = off[-1]
    ncol = Z + n
    rows, cols, vals, rlo, rhi = [], [], [], [], []
    r = 0
    big = 1e9
    for c in range(1, n + 1):
        wi = Z + c - 1
        # bet: (n-1) + sum_{d<c} gam_d - 3 sum_{d>c} gam_d
        # cc : (2c-n-1) + sum_{d<c} bet_d - sum_{d>c} bet_d
        # cf : (2c-n-1) - 2 sum_{d<c} bet_d
        consts = [(n - 1), (2 * c - n - 1), (2 * c - n - 1)]
        for q in range(3):
            rows.append(r); cols.append(wi); vals.append(1.0)
            for d in range(1, n + 1):
                if d == c:
                    continue
                for o, (g, b) in enumerate(options[d - 1]):
                    if q == 0:
                        a = g if d < c else -3 * g
                    elif q == 1:
                        a = b if d < c else -b
                    else:
                        a = -2 * b if d < c else 0
                    if a != 0:
                        rows.append(r); cols.append(off[d - 1] + o); vals.append(-float(a))
            rlo.append(float(consts[q])); rhi.append(big)
            r += 1
    for d in range(1, n + 1):
        for o in range(nz[d - 1]):
            rows.append(r); cols.append(off[d - 1] + o); vals.append(1.0)
        rlo.append(1.0); rhi.append(1.0); r += 1
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, ncol))
    cost = np.zeros(ncol); cost[Z:] = 1.0
    clo = np.concatenate([np.zeros(Z), -big * np.ones(n)])
    chi = np.concatenate([np.ones(Z), big * np.ones(n)])
    return A, rlo, rhi, cost, clo, chi, off, Z


def p2_solve(n, options, integer=True, **kw):
    A, rlo, rhi, cost, clo, chi, off, Z = p2_model(n, options)
    integ = [1] * Z + [0] * n if integer else None
    res = solve_highs(cost, A, rlo, rhi, clo, chi, integ, maximize=False, **kw)
    res['choice'] = [int(np.argmax(res['x'][off[d]:off[d + 1]])) for d in range(n)]
    res['weights'] = [res['x'][off[d]:off[d + 1]] for d in range(n)]
    return res


def p2_V_k(n, k, **kw):
    opts = [(Fr(i, k), Fr(j, k)) for i in range(k + 1) for j in range(k + 1)]
    scaled = [(i, j) for i in range(k + 1) for j in range(k + 1)]   # scaled by k
    # scale constants: multiply whole model by k -> constants * k
    # simpler: use fractional coefficients directly
    kw.setdefault('abs_gap', 0.5 / k)
    res = p2_solve(n, [[(float(g), float(b)) for g, b in opts]] * n, integer=True, **kw)
    gam = {d + 1: opts[res['choice'][d]][0] for d in range(n)}
    bet = {d + 1: opts[res['choice'][d]][1] for d in range(n)}
    val = Fr(p2_guarantee_sum(n, gam, bet), n * (n - 1))
    return val, (gam, bet), res
