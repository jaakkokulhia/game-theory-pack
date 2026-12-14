"""Proposition 11 (prop:exact) of the paper, for the bet 1: strategies, solver records, models and exact
certificates for the losses with k equally likely outcomes.

Part 1 (integer programmes). For every case of the proposition the integer programme of the paper is solved
again with HiGHS: for the first player the one-hot model over the behavioural options (kuhn.p1_model, objective
n(n-1)k^2 g, absolute gap 0.5), for the second the model with integer numerators (p2perfect.p2_int_model,
objective n(n-1)h, absolute gap 0.5/k). The model is written in MPS format, and the status, objective, dual
bound, gap, node count and the value of the linear relaxation are recorded with the strategy found, in exact
fractions. The strategy is evaluated exactly by kuhn.py and by the evaluator of this file, written separately.

Part 2 (certificates). Lower bounds on the losses that hold for every k, checked in exact arithmetic.
  (a) n = 3. After the dominance steps "card 1 never calls, card 3 always calls", with b1, b2, b3 the betting
      and t2 the calling probabilities and u = b2 + (1-b2) t2,
          G = n(n-1) g = -2 + min(2 - b3 - u, 1 - 2 b3 + 2u - b2) + min(b1 + b3, 2 b3 - 2 b1).
      The program checks this identity against the evaluator on every strategy with k <= 8 outcomes, checks the
      dominance steps by enumerating all strategies with k <= 5 outcomes, and maximises G over all strategies
      with k <= 30 outcomes by enumeration.
  (b) n = 4 and 8. For a strategy x of the second player and penalties pen(c, q) on the first player's options,
      E = sum_c max_q (value of option q with card c against x + pen(c, q)) bounds G(r) + sum pen.r for every
      strategy r of the first player, since G(r) <= payoff(r, x). CERT_B lists x, pen and E; with
      b = B(1) + B(2) for n = 8 they give G <= N - 2|b - 3/4|, and for n = 4, with B(1) and B(2),
      G <= N - 2(B(1) - 1/4), G <= N - 2(1/4 - B(1)) + B(2) and G <= N - B(2).
  (c) n = 6j+4 in {4, 10, 16, 22}, odd k. With T_c the second player's total betting probability after a check
      over the cards up to c, a strategy with k outcomes has T_c in Z/k, so T_c != j + 1/2; the least c in
      [d1, d2-1] with T_c > j + 1/2 (or c = d2 if there is none) is a "crossing card" p, and then
      T_{p-1} <= j + 1/2 - 1/(2k) (if p > d1) and T_p >= j + 1/2 + 1/(2k) (if p < d2). For each p the program
      gives a strategy x_p of the first player and multipliers l1, l2 >= 0, found by linear programming and
      checked exactly, such that for every y in [0,1]^(2n)
          payoff(x_p, y) + l1 (T_{p-1}(y) - j - 1/2) + l2 (j + 1/2 - T_p(y)) >= N,
      so that on the strategies with crossing card p, H(y) >= payoff(x_p, y) >= N + (l1 + l2)/(2k), and
      l1 + l2 >= 4j + 1, which gives H - N >= (4j+1)/(2k) = (2n-5)/(6k).
Writes ../data/prop_exact.json and ../data/prop_exact_models/*.mps.gz (models only when --models is given).
Usage: python3 prop_exact.py [--no-ip] [--models]   (--no-ip: the certificates only, keeping the stored records of
       the integer programmes; --models: also write the models)
"""
import os, sys, json, math, time, gzip, shutil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import numpy as np
import highspy
from scipy.optimize import linprog
import kuhn
from kuhn import p1_model, grid_options, plan_from_behaviour, p1_guarantee_sum, p2_guarantee_sum
from p2perfect import p2_int_model
from kuhn_beta import params
from blocks import Vstar

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
MODELS = os.path.join(DATA, 'prop_exact_models')

CASES_A = [(3, k) for k in range(1, 31) if k % 3]
CASES_B = [(4, k) for k in range(1, 25)] + [(8, k) for k in range(1, 17)]
CASES_C = [(n, k) for n in (4, 10, 16, 22) for k in range(1, 26)]


def sgn(x):
    return (x > 0) - (x < 0)


def Nsum(n):
    """n(n-1)V(n) for the bet 1"""
    return Vstar(n) * n * (n - 1)


# ---------------------------------------------------------------------------- evaluators written for this file
def g_sum(n, beh):
    """n(n-1) times the first player's guarantee; beh[c] = (probability of betting, of calling after a check and a bet)."""
    B = {c: Fr(beh[c][0]) for c in beh}
    K = {c: (1 - B[c]) * Fr(beh[c][1]) for c in beh}
    F = {c: (1 - B[c]) * (1 - Fr(beh[c][1])) for c in beh}
    tot = Fr(0)
    for d in range(1, n + 1):
        cs = [c for c in range(1, n + 1) if c != d]
        fold = sum(B[c] for c in cs)
        call = sum(2 * sgn(c - d) * B[c] for c in cs)
        chk = sum(sgn(c - d) * (K[c] + F[c]) for c in cs)
        bet = sum(2 * sgn(c - d) * K[c] - F[c] for c in cs)
        tot += min(fold, call) + min(chk, bet)
    return tot


def option_table(n):
    """The first player's winnings with card c and option q (B bet, K check and call, F check and fold), summed over
    the second player's cards, against her strategy y: const + sum coef * y[key], key ('g', d) for her calling
    and ('e', d) for her betting after a check."""
    out = {}
    for c in range(1, n + 1):
        out[(c, 'B')] = (n - 1, {('g', d): (1 if d < c else -3) for d in range(1, n + 1) if d != c})
        out[(c, 'K')] = (2 * c - n - 1, {('e', d): (1 if d < c else -1) for d in range(1, n + 1) if d != c})
        out[(c, 'F')] = (2 * c - n - 1, {('e', d): -2 for d in range(1, c)})
    return out


def option_value(OT, c, q, y):
    const, co = OT[(c, q)]
    return Fr(const) + sum(Fr(a) * y[key] for key, a in co.items())


def h_sum(n, gam, eta):
    """n(n-1) times what the first player can get against the second player's strategy (gam: calling, eta: betting
    after a check)"""
    OT = option_table(n)
    y = {('g', d): Fr(gam[d]) for d in gam}; y.update({('e', d): Fr(eta[d]) for d in eta})
    return sum(max(option_value(OT, c, q, y) for q in 'BKF') for c in range(1, n + 1))


# ---------------------------------------------------------------------------- part 1: integer programmes
def highs_run(cost, A, rlo, rhi, clo, chi, integ, maximize, abs_gap, mps=None, time_limit=None):
    import scipy.sparse as sp
    A = sp.csc_matrix(A)
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    lp = highspy.HighsLp()
    lp.num_col_, lp.num_row_ = A.shape[1], A.shape[0]
    lp.col_cost_ = np.asarray(cost, float); lp.col_lower_ = np.asarray(clo, float); lp.col_upper_ = np.asarray(chi, float)
    lp.row_lower_ = np.asarray(rlo, float); lp.row_upper_ = np.asarray(rhi, float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr; lp.a_matrix_.index_ = A.indices; lp.a_matrix_.value_ = A.data.astype(float)
    lp.a_matrix_.num_col_, lp.a_matrix_.num_row_ = A.shape[1], A.shape[0]
    if integ is not None:
        lp.integrality_ = [highspy.HighsVarType.kInteger if i else highspy.HighsVarType.kContinuous for i in integ]
    lp.sense_ = highspy.ObjSense.kMaximize if maximize else highspy.ObjSense.kMinimize
    h.passModel(lp)
    h.setOptionValue('mip_rel_gap', 0.0)
    if abs_gap is not None:
        h.setOptionValue('mip_abs_gap', abs_gap)
    if time_limit is not None:
        h.setOptionValue('time_limit', float(time_limit))
    if mps:
        h.writeModel(mps)
        with open(mps, 'rb') as f, gzip.open(mps + '.gz', 'wb') as g:
            shutil.copyfileobj(f, g)
        os.remove(mps)
    t0 = time.time(); h.run(); secs = time.time() - t0
    info = h.getInfo()
    rec = dict(status=h.modelStatusToString(h.getModelStatus()), objective=info.objective_function_value,
               seconds=round(secs, 3))
    if integ is not None:
        rec.update(dual_bound=info.mip_dual_bound, gap=info.mip_gap, nodes=int(info.mip_node_count))
    return rec, np.array(h.getSolution().col_value)


def solve_p1(n, k, models):
    beh, plans = grid_options(k)
    A, rlo, rhi, cost, clo, chi, off, Z = p1_model(n, [plans] * n)
    integ = [1] * Z + [0] * (2 * n)
    mps = os.path.join(MODELS, 'p1_n%d_k%d.mps' % (n, k)) if models else None
    rec, x = highs_run(cost, A, rlo, rhi, clo, chi, integ, True, 0.5, mps)
    relax, _ = highs_run(cost, A, rlo, rhi, clo, chi, None, True, None)
    rec['lp_relaxation'] = relax['objective']
    choice = [int(np.argmax(x[off[c]:off[c + 1]])) for c in range(n)]
    strat = {c + 1: beh[choice[c]] for c in range(n)}
    return rec, strat


def solve_p2(n, k, models):
    A, rlo, rhi, cost, clo, chi, integ = p2_int_model(n, k)
    mps = os.path.join(MODELS, 'p2_n%d_k%d.mps' % (n, k)) if models else None
    rec, x = highs_run(cost, A, rlo, rhi, clo, chi, integ, False, 0.5 / k, mps, time_limit=600)
    relax, _ = highs_run(cost, A, rlo, rhi, clo, chi, None, False, None)
    rec['lp_relaxation'] = relax['objective']
    xi = np.round(x).astype(int)
    gam = {d: Fr(int(xi[d - 1]), k) for d in range(1, n + 1)}
    eta = {d: Fr(int(xi[n + d - 1]), k) for d in range(1, n + 1)}
    return rec, gam, eta


def loss_formula(part, n, k):
    if part == 'a':
        return Fr(3 * math.ceil(Fr(k, 3)) - 1, 3 * k * k)
    if part == 'b':
        return Fr(1, 2 * k) if k % 2 else (Fr(1, k) if k % 4 == 2 else Fr(0))
    return Fr(2 * n + 1, 6) if k == 1 else (Fr(2 * n - 5, 6 * k) if k % 2 else Fr(0))


def part1(models):
    small = json.load(open(os.path.join(DATA, 'small_results.json')))
    stored = {}
    for n in (3, 4, 8):
        for row in small['p1_gap_n%d' % n]:
            stored[('p1', n, row[0])] = (Fr(row[1]), Fr(row[2]))
    for n in (4, 10, 16, 22):
        for row in small['p2_gap_n%d' % n]:
            stored[('p2', n, row[0])] = (Fr(row[1]), Fr(row[2]))
    out = {}
    for part, cases in (('a', CASES_A), ('b', CASES_B)):
        rows = []
        for n, k in cases:
            rec, strat = solve_p1(n, k, models)
            G1 = g_sum(n, strat)
            G2 = p1_guarantee_sum(n, {c: plan_from_behaviour(*strat[c]) for c in strat})
            assert G1 == G2, (n, k)
            loss = Nsum(n) - G1
            assert loss == loss_formula(part, n, k), (part, n, k, loss)
            assert (Fr(G1, n * (n - 1)), loss) == stored[('p1', n, k)], (n, k)
            # optimality from the solver: the guarantee scaled by k^2 is whole (Lemma integrality), and the dual
            # bound lies below the next whole number above the incumbent
            assert rec['status'] == 'Optimal' and rec['dual_bound'] < G1 * k * k + 1 - 1e-6, (n, k, rec)
            rows.append(dict(n=n, k=k, loss_sum=str(loss), value_per_deal=str(Fr(G1, n * (n - 1))),
                             guarantee_sum_times_k2=str(G1 * k * k),
                             bet=[str(strat[c][0]) for c in range(1, n + 1)],
                             call=[str(strat[c][1]) for c in range(1, n + 1)], solver=rec))
            print(part, n, k, 'loss', loss, 'nodes', rec['nodes'], 'bound %.4f' % rec['dual_bound'], 'obj %.4f' % rec['objective'],
                  'relax %.4f' % rec['lp_relaxation'], '%.2fs' % rec['seconds'], flush=True)
        out[part] = rows
    rows = []
    for n, k in CASES_C:
        if k == 1:
            continue
        rec, gam, eta = solve_p2(n, k, models)
        H1 = h_sum(n, gam, eta)
        H2 = p2_guarantee_sum(n, gam, eta)
        assert H1 == H2, (n, k)
        loss = H1 - Nsum(n)
        assert loss == loss_formula('c', n, k), (n, k, loss)
        assert (Fr(H1, n * (n - 1)), loss) == stored[('p2', n, k)], (n, k)
        assert rec['status'] == 'Optimal' and rec['dual_bound'] > H1 - Fr(1, k) + 1e-6, (n, k, rec)
        rows.append(dict(n=n, k=k, loss_sum=str(loss), value_per_deal=str(Fr(H1, n * (n - 1))),
                         call=[str(gam[d]) for d in range(1, n + 1)], bet_after_check=[str(eta[d]) for d in range(1, n + 1)],
                         solver=rec))
        print('c', n, k, 'loss', loss, 'nodes', rec['nodes'], 'bound %.4f' % rec['dual_bound'], 'obj %.4f' % rec['objective'],
              'relax %.4f' % rec['lp_relaxation'], '%.2fs' % rec['seconds'], flush=True)
    out['c'] = rows
    return out


# ---------------------------------------------------------------------------- part 2 (a): three cards
def G3_closed(k, b1, b2, b3, t):
    """k^2 G for n = 3 after the dominance steps; arguments are numerators over k (numpy arrays or ints)"""
    U = k * b2 + (k - b2) * t
    return (-2 * k * k + np.minimum(2 * k * k - k * b3 - U, k * k - 2 * k * b3 + 2 * U - k * b2)
            + k * np.minimum(b1 + b3, 2 * b3 - 2 * b1))


def cert_a():
    res = dict(identity_checked_k=[], dominance_checked_k=[], maxima=[])
    for k in range(1, 9):                        # the closed form against the evaluator, every strategy
        for b1 in range(k + 1):
            for b2 in range(k + 1):
                for b3 in range(k + 1):
                    for t in range(k + 1):
                        beh = {1: (Fr(b1, k), Fr(0)), 2: (Fr(b2, k), Fr(t, k)), 3: (Fr(b3, k), Fr(1))}
                        assert g_sum(3, beh) * k * k == G3_closed(k, b1, b2, b3, t), (k, b1, b2, b3, t)
        res['identity_checked_k'].append(k)
    for k in range(1, 6):                        # the dominance steps: all strategies, both calls free
        best_all = max(g_sum(3, {1: (Fr(a, k), Fr(e, k)), 2: (Fr(b, k), Fr(f, k)), 3: (Fr(c, k), Fr(g, k))})
                       for a in range(k + 1) for b in range(k + 1) for c in range(k + 1)
                       for e in range(k + 1) for f in range(k + 1) for g in range(k + 1))
        g = np.arange(k + 1)
        B1, B2, B3, T = np.meshgrid(g, g, g, g, indexing='ij')
        assert best_all * k * k == int(G3_closed(k, B1, B2, B3, T).max()), k
        res['dominance_checked_k'].append(k)
    for k in range(1, 31):                       # the maximum over all strategies with k outcomes
        g = np.arange(k + 1, dtype=np.int64)
        B1, B2, B3, T = np.meshgrid(g, g, g, g, indexing='ij')
        best = int(G3_closed(k, B1, B2, B3, T).max())
        loss = Nsum(3) - Fr(best, k * k)
        expect = Fr(0) if k % 3 == 0 else Fr(3 * math.ceil(Fr(k, 3)) - 1, 3 * k * k)
        assert loss == expect, (k, loss, expect)
        res['maxima'].append([k, best, str(loss)])
    return res


# ---------------------------------------------------------------------------- part 2 (b): four and eight cards
def _y(gam, eta):
    y = {('g', d + 1): Fr(v) for d, v in enumerate(gam)}
    y.update({('e', d + 1): Fr(v) for d, v in enumerate(eta)})
    return y

CERT_B = {
    8: [dict(name='b <= 3/4 side', pen={(1, 'B'): -2, (2, 'B'): -2}, E=Fr(-5),
             gam=[0, 0, 0, 0, 1, 1, 1, 1], eta=[1, 0, 0, 0, 0, 1, 1, 1],
             gives='G <= N - 2(3/4 - b), b = B(1) + B(2)'),
        dict(name='b >= 3/4 side', pen={(1, 'B'): 2, (2, 'B'): 2}, E=Fr(-2),
             gam=[0, 0, 1, Fr(1, 3), 1, 1, 1, 1], eta=[1, Fr(1, 3), 0, 0, 1, 1, 1, 1],
             gives='G <= N - 2(b - 3/4), b = B(1) + B(2)')],
    4: [dict(name='B(1) >= 1/4 side', pen={(1, 'B'): 2}, E=Fr(0),
             gam=[0, Fr(2, 3), 1, 1], eta=[Fr(2, 3), 0, 1, 1], gives='G <= N - 2(B(1) - 1/4)'),
        dict(name='B(1) <= 1/4 side', pen={(1, 'B'): -2, (2, 'B'): -1}, E=Fr(-1),
             gam=[0, Fr(1, 9), Fr(2, 9), 1], eta=[Fr(1, 3), 0, 0, 1], gives='G <= N - 2(1/4 - B(1)) + B(2)'),
        dict(name='card 2 bets', pen={(2, 'B'): 1}, E=Fr(-1, 2),
             gam=[0, 0, 1, 1], eta=[Fr(1, 2), 0, Fr(1, 2), 1], gives='G <= N - B(2)')],
}


def cert_b():
    out = {}
    for n, certs in CERT_B.items():
        OT = option_table(n); rows = []
        for ct in certs:
            y = _y(ct['gam'], ct['eta'])
            assert all(0 <= v <= 1 for v in y.values())
            E = sum(max(option_value(OT, c, q, y) + Fr(ct['pen'].get((c, q), 0)) for q in 'BKF') for c in range(1, n + 1))
            assert E == ct['E'], (n, ct['name'], E)
            rows.append(dict(name=ct['name'], second_player_call=[str(Fr(v)) for v in ct['gam']],
                             second_player_bet_after_check=[str(Fr(v)) for v in ct['eta']],
                             penalties={'%d%s' % cq: str(Fr(v)) for cq, v in ct['pen'].items()}, E=str(E),
                             N=str(Nsum(n)), gives=ct['gives']))
        out[n] = rows
    # the consequence for every k: the bound 2 dist(pi, Z/k) of the proposition
    for k in range(1, 200):
        for n, pi in ((4, Fr(1, 4)), (8, Fr(3, 4))):
            d = min(abs(pi - Fr(i, k)) for i in range(k + 1))
            assert 2 * d == loss_formula('b', n, k) and 2 * d <= Fr(1, k)
    return out


# ---------------------------------------------------------------------------- part 2 (c): the second player
def leaf_rows(n):
    """for each crossing card p the leaf constraints as (coefficients over y, h-part); each means coef.y <= h-part - delta"""
    P = params(n, 1); d1, d2 = P['d1'], P['d2']; j = (n - 4) // 6; h = Fr(2 * j + 1, 2)
    T = lambda c: {('e', d): 1 for d in range(1, c + 1)}
    leaves = []
    for p in range(d1, d2 + 1):
        rows, descs = [], []
        if p > d1:
            rows.append((T(p - 1), h)); descs.append('T_%d <= %s - delta' % (p - 1, h))          # multiplier l1
        if p < d2:
            rows.append(({key: -v for key, v in T(p).items()}, -h)); descs.append('T_%d >= %s + delta' % (p, h))  # l2
        leaves.append((p, rows, descs))
    return leaves


def leaf_lp(n, rows, delta):
    OT = option_table(n); nv = 3 * n
    idx = {('g', d): d - 1 for d in range(1, n + 1)}; idx.update({('e', d): n + d - 1 for d in range(1, n + 1)})
    A, b, tags = [], [], []
    for c in range(1, n + 1):
        for q in 'BKF':
            const, co = OT[(c, q)]; r = np.zeros(nv); r[2 * n + c - 1] = -1
            for key, a in co.items(): r[idx[key]] += a
            A.append(r); b.append(-const); tags.append((c, q))
    for co, hp in rows:
        r = np.zeros(nv)
        for key, a in co.items(): r[idx[key]] += float(a)
        A.append(r); b.append(float(hp - delta)); tags.append('leaf')
    cost = np.zeros(nv); cost[2 * n:] = 1
    res = linprog(cost, A_ub=np.array(A), b_ub=np.array(b), bounds=[(0, 1)] * (2 * n) + [(None, None)] * n, method='highs-ds')
    mg = -res.ineqlin.marginals
    return {tags[i]: mg[i] for i in range(3 * n)}, [mg[i] for i in range(3 * n, len(tags))]


def check_leaf(n, x, rows, lam):
    """exactly: min over y in [0,1]^(2n) of payoff(x, y) + sum lam_i (coef_i.y - h_i)"""
    OT = option_table(n); const = Fr(0); coef = {}
    for c in range(1, n + 1):
        assert all(x[(c, q)] >= 0 for q in 'BKF') and sum(x[(c, q)] for q in 'BKF') == 1
        for q in 'BKF':
            cst, co = OT[(c, q)]; const += x[(c, q)] * cst
            for key, a in co.items(): coef[key] = coef.get(key, Fr(0)) + x[(c, q)] * a
    for (co, hp), l in zip(rows, lam):
        assert l >= 0
        for key, a in co.items(): coef[key] = coef.get(key, Fr(0)) + l * a
        const -= l * hp
    return const + sum(min(Fr(0), v) for v in coef.values())


def cert_c():
    out = {}
    for n in (4, 10, 16, 22):
        j = (n - 4) // 6; N = Nsum(n); rows_out = []
        for p, rows, descs in leaf_rows(n):
            xf, lf = leaf_lp(n, rows, 1 / 6)
            x = {}
            for c in range(1, n + 1):
                v = [Fr(max(0.0, xf[(c, q)])).limit_denominator(1000) for q in 'BKF']
                s = sum(v); v = [w / s for w in v]
                x.update({(c, q): w for q, w in zip('BKF', v)})
            lam = [Fr(l).limit_denominator(1000) for l in lf]
            C = check_leaf(n, x, rows, lam)
            assert C == N and sum(lam) >= 4 * j + 1, (n, p, C, lam)
            # the multipliers and probabilities stated in the paper
            P_ = params(n, 1); d1, d2 = P_['d1'], P_['d2']
            if p == d2:
                assert lam == [4 * j + 1], (n, p, lam)
            elif p == d1:
                assert lam == [4 * j + 3], (n, p, lam)
            else:
                assert lam == [2 * (p - d1), 4 * j + 3 - 2 * (p - d1)], (n, p, lam)
            assert all(v.denominator in (1, 3) for v in x.values()), (n, p)
            rows_out.append(dict(p=p, constraints=descs,
                                 multipliers=[str(l) for l in lam], sum_multipliers=str(sum(lam)),
                                 first_player_bet=[str(x[(c, 'B')]) for c in range(1, n + 1)],
                                 first_player_check_call=[str(x[(c, 'K')]) for c in range(1, n + 1)],
                                 first_player_check_fold=[str(x[(c, 'F')]) for c in range(1, n + 1)],
                                 min_over_box=str(C)))
        P = params(n, 1)
        out[n] = dict(j=j, d1=P['d1'], d2=P['d2'], h=str(Fr(2 * j + 1, 2)), N=str(N), needed=4 * j + 1, leaves=rows_out)
        print('c certificates n=%d: %d leaves, multiplier sums %s' % (n, len(rows_out), [r['sum_multipliers'] for r in rows_out]), flush=True)
    return out


def main():
    os.makedirs(MODELS, exist_ok=True)
    out = dict(description=__doc__)
    path = os.path.join(DATA, 'prop_exact.json')
    if '--no-ip' not in sys.argv:
        out['integer_programmes'] = part1('--models' in sys.argv)
        out['highspy_version'] = __import__('importlib').metadata.version('highspy')
    elif os.path.exists(path):              # keep the stored records of the integer programmes
        old = json.load(open(path))
        for key in ('integer_programmes', 'highspy_version'):
            if key in old:
                out[key] = old[key]
    t0 = time.time(); out['certificate_a'] = cert_a(); print('a certificates %.1fs' % (time.time() - t0), flush=True)
    out['certificate_b'] = cert_b(); print('b certificates checked', flush=True)
    out['certificate_c'] = cert_c()
    json.dump(out, open(path, 'w'), indent=1, default=str)
    print('wrote prop_exact.json')


if __name__ == '__main__':
    main()
