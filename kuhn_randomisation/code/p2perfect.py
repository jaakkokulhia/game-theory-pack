"""P2 (the responder) with k equally likely outcomes per decision. P2 acts once per deal,
so her probabilities gamma_d = i/k (call), beta_d = j/k (bet after check) enter linearly:
an integer programme with 2n integer variables. V2(k) = min over grid of P1's best-reply value."""
import os, sys, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kuhn import *
from perfect import Vstar

def p2_int_model(n, k):
    # columns: i_1..i_n (call numerators), j_1..j_n (bet numerators), w_1..w_n
    ncol = 3 * n
    rows, cols, vals, rlo, rhi = [], [], [], [], []
    r = 0
    BIG = 1e9
    for c in range(1, n + 1):
        wi = 2 * n + c - 1
        # k*w_c >= k*const + sum coef*numerator
        # bet: (n-1) + sum_{d<c} gam_d - 3 sum_{d>c} gam_d
        rows.append(r); cols.append(wi); vals.append(k)
        for d in range(1, n + 1):
            if d == c: continue
            rows.append(r); cols.append(d - 1); vals.append(-(1.0 if d < c else -3.0))
        rlo.append(k * (n - 1)); rhi.append(BIG); r += 1
        # check-call: (2c-n-1) + sum_{d<c} bet_d - sum_{d>c} bet_d
        rows.append(r); cols.append(wi); vals.append(k)
        for d in range(1, n + 1):
            if d == c: continue
            rows.append(r); cols.append(n + d - 1); vals.append(-(1.0 if d < c else -1.0))
        rlo.append(k * (2 * c - n - 1)); rhi.append(BIG); r += 1
        # check-fold: (2c-n-1) - 2 sum_{d<c} bet_d
        rows.append(r); cols.append(wi); vals.append(k)
        for d in range(1, c):
            rows.append(r); cols.append(n + d - 1); vals.append(2.0)
        rlo.append(k * (2 * c - n - 1)); rhi.append(BIG); r += 1
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, ncol))
    cost = np.zeros(ncol); cost[2 * n:] = 1.0
    clo = np.concatenate([np.zeros(2 * n), -BIG * np.ones(n)])
    chi = np.concatenate([k * np.ones(2 * n), BIG * np.ones(n)])
    integ = [1] * (2 * n) + [0] * n
    return A, rlo, rhi, cost, clo, chi, integ

def p2_Vk(n, k, time_limit=600):
    A, rlo, rhi, cost, clo, chi, integ = p2_int_model(n, k)
    res = solve_highs(cost, A, rlo, rhi, clo, chi, integ, maximize=False,
                      abs_gap=0.5 / k, time_limit=time_limit)
    x = np.round(res['x']).astype(int)
    gam = {d: Fr(int(x[d - 1]), k) for d in range(1, n + 1)}
    bet = {d: Fr(int(x[n + d - 1]), k) for d in range(1, n + 1)}
    val = Fr(p2_guarantee_sum(n, gam, bet), n * (n - 1))
    return val, (gam, bet), res['status']

if __name__ == '__main__':
    n0, n1, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    out = {}
    for n in range(n0, n1 + 1):
        t0 = time.time()
        vs = Vstar(n)
        row = []
        for k in range(1, kmax + 1):
            v, y, st = p2_Vk(n, k)
            assert st == 'Optimal', st
            row.append((k, v))
        gaps = [(v - vs) * n * (n - 1) for k, v in row]   # P2's loss over V*, summed over deals
        perf = [k for k, v in row if v == vs]
        out[n] = dict(perfect=perf, gaps=[str(g) for g in gaps])
        print(f"n={n:3d} r={n%18:2d} perfect k: {perf}  gap*n(n-1): {' '.join(str(g) for g in gaps[:8])} ({time.time()-t0:.1f}s)", flush=True)
    json.dump(out, open(f'p2perfect_{n0}_{n1}_{kmax}.json', 'w'))
