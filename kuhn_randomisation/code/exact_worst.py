"""Exact minimum over p in [1/2-e, 1/2+e] of the guarantee of a coin strategy.
G(x,p) = min over the responder's pure replies y of f_y(p), each f_y a polynomial of degree <= 2
in p. The minimum over the band is attained at an end, or at the vertex of some f_y that is a best
reply near the minimiser. Candidates: the ends, 2001 equally spaced points, and the vertices of the
best replies found at those points; G is evaluated exactly at every candidate."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from robust import plan_at, G_exact, describe
from kuhn import sgn

def parse(desc):
    kinds = {}
    for tok in desc.split():
        c, act = tok.split(':'); c = int(c)
        if act == 'bet': kinds[c] = ('1', '0'); continue
        first, second = act.split('/')
        s = '0' if first == 'chk' else first.split('@')[1]
        t = {'fold': '0', 'call': '1'}.get(second, second.split('@')[1] if '@' in second else None)
        kinds[c] = (s, t)
    return kinds

def best_reply_coeffs(n, kinds, p):
    """Coefficients (a2, a1, a0) of f_y(p) for the best reply y at p (sum over deals)."""
    def plan_poly(kd):
        # B, CC, CF as polynomials in p: coefficient lists [c0, c1, c2]
        def pr(kind):
            return {'0': [0, 0, 0], '1': [1, 0, 0], 'H': [0, 1, 0], 'T': [1, -1, 0]}[kind]
        s, t = pr(kd[0]), pr(kd[1])
        one_minus_s = [1 - s[0], -s[1], -s[2]]
        def mul(a, b):
            out = [0, 0, 0]
            for i in range(3):
                for j in range(3):
                    if i + j < 3: out[i + j] += a[i] * b[j]
            return out
        one_minus_t = [1 - t[0], -t[1], -t[2]]
        return s, mul(one_minus_s, t), mul(one_minus_s, one_minus_t)
    polys = {c: plan_poly(kinds[c]) for c in kinds}
    plan = {c: plan_at(kinds[c], p) for c in kinds}
    tot = [0, 0, 0]
    for d in range(1, n + 1):
        f = [[0, 0, 0] for _ in range(4)]; v = [0, 0, 0, 0]
        for c in range(1, n + 1):
            if c == d: continue
            g = sgn(c - d); B, CC, CF = polys[c]; Bv, CCv, CFv = plan[c]
            for i in range(3):
                f[0][i] += B[i]; f[1][i] += 2 * g * B[i]
                f[2][i] += g * (CC[i] + CF[i]); f[3][i] += 2 * g * CC[i] - CF[i]
            v[0] += Bv; v[1] += 2 * g * Bv; v[2] += g * (CCv + CFv); v[3] += 2 * g * CCv - CFv
        i1 = 0 if v[0] <= v[1] else 1; i2 = 2 if v[2] <= v[3] else 3
        for i in range(3): tot[i] += f[i1][i] + f[i2][i]
    return tot

def exact_worst(n, kinds, e, samples=2000):
    lo, hi = Fr(1, 2) - e, Fr(1, 2) + e
    cands = {lo, hi}
    pts = [lo + (hi - lo) * i / samples for i in range(samples + 1)] if e > 0 else [lo]
    cands.update(pts)
    for p in pts:
        c0, c1, c2 = best_reply_coeffs(n, kinds, p)
        if c2 > 0:
            v = Fr(-c1, 2 * c2)
            if lo <= v <= hi: cands.add(v)
    best = min((G_exact(n, kinds, p), p) for p in cands)
    return best

if __name__ == '__main__':
    import json
    rx = json.load(open('robust_extra.json'))
    worst_diff = 0
    for n, d in rx.items():
        n = int(n)
        for e, R, fair, desc in d['rows']:
            kinds = parse(desc)
            assert describe(kinds) == desc
            w, p = exact_worst(n, kinds, Fr(e), samples=400)
            if w != Fr(R): print("MISMATCH", n, e, R, w, p)
            worst_diff = max(worst_diff, abs(float(w - Fr(R))))
    print("max |exact - stored| =", worst_diff)
