"""Independent cross-check in floating point (NumPy), with methods different from those of the main programs.
 1. The symmetric equilibrium of the finite war of attrition by a projected-gradient iteration p <- P(p + eta A p),
    which converges because the payoff matrix is negative definite on the tangent space of the simplex (Lemma 2);
    compared with the closed form of Theorem 3.
 2. The number of subgame-perfect equilibria by counting the Nash equilibria of the stage games along the symmetric
    path only (no enumeration of plans), compared with the formula of Theorem 8.
Writes crosscheck.json."""
import json, math, sys, time
import numpy as np
from fractions import Fraction as F
from woa_complete_core import closed_form

T0 = time.time()

def matrix(V, a, x):
    t = np.arange(x + 1)[:, None]; s = np.arange(x + 1)[None, :]
    return np.where(t > s, V - s, np.where(t < s, -t, a * V - t)).astype(float)

def project_simplex(v):
    u = np.sort(v)[::-1]; css = np.cumsum(u)
    k = np.nonzero(u * np.arange(1, len(v) + 1) > (css - 1))[0][-1]
    tau = (css[k] - 1) / (k + 1)
    return np.maximum(v - tau, 0)

def symmetric_by_projection(V, a, x, iters=200000):
    A = matrix(V, a, x)
    eta = 1.0 / (np.abs(A).max() * (x + 1))
    p = np.full(x + 1, 1.0 / (x + 1))
    for it in range(iters):
        q = project_simplex(p + eta * (A @ p))
        if np.abs(q - p).max() < 1e-15: break
        p = q
    return p, it

rng = np.random.default_rng(11); rows = []; worst = 0.0
for _ in range(60):
    x = int(rng.integers(1, 16)); a = [F(0), F(1, 4), F(1, 3), F(1, 2)][int(rng.integers(0, 4))]
    V = F(int(rng.integers(1, 40)), int(rng.integers(1, 5)))
    p_num, its = symmetric_by_projection(float(V), float(a), x)
    p_exact, supp, val = closed_form(V, a, x)
    err = float(np.abs(p_num - np.array([float(v) for v in p_exact])).max())
    worst = max(worst, err); rows.append({"x": x, "alpha": str(a), "V": str(V), "err": err, "iters": its})
assert worst < 1e-6, worst
print("1. projected gradient agrees with the closed form: largest difference %.2e over %d games" % (worst, len(rows)))

def spe_count(V, a, x):
    """number of SPE when V > 1 and aV is not an integer: walk back along the symmetric path; at a node with symmetric
    continuation value W, the stage game (w = W - 1) has 1 equilibrium if w > 0 and 3 if w < 0; choosing an asymmetric
    one fixes play before it (one equilibrium per earlier node)."""
    W = a * V; count = 1
    for tau in range(x - 1, -1, -1):
        w = W - 1
        assert abs(w) > 1e-12
        if w > 0:
            W = w                         # both stay
        else:
            count += 2                    # two asymmetric equilibria at this node, each with a unique past
            s = (1 - a) * V / ((1 - a) * V - w)
            W = a * V * (1 - s)
    return count

cnt = 0
for a in (0.0, 0.25, 1 / 3, 0.5):
    for x in range(1, 40):
        for V in np.linspace(1.05, 2 * x + 3, 57):
            if abs(a * V - round(a * V)) < 1e-9: continue
            assert spe_count(V, a, x) == 1 + 2 * max(0, x - math.floor(a * V)), (a, x, V)
            cnt += 1
print("2. counts of subgame-perfect equilibria agree with 1 + 2(x - floor(aV)) in %d games" % cnt)
json.dump({"proj_games": len(rows), "proj_worst": worst, "spe_games": cnt, "seconds": round(time.time() - T0, 1)},
          open("crosscheck.json", "w"), indent=1)
