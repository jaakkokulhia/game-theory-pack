"""Minimal exact univariate rational functions over Q (no CAS available)."""
from fractions import Fraction as Fr

def _norm(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return tuple(p)

def padd(p, q):
    n = max(len(p), len(q)); return _norm([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])
def pneg(p): return tuple(-a for a in p)
def psub(p, q): return padd(p, pneg(q))
def pmul(p, q):
    if not p or not q: return ()
    r = [Fr(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b in enumerate(q): r[i+j] += a*b
    return _norm(r)
def pdivmod(p, q):
    p = list(p); qd = len(q)-1; lead = q[-1]
    if len(p) <= qd: return (), _norm(p)
    out = [Fr(0)]*(len(p)-qd)
    for i in range(len(p)-1, qd-1, -1):
        coef = p[i]/lead; out[i-qd] = coef
        if coef:
            for j in range(qd+1): p[i-qd+j] -= coef*q[j]
    return _norm(out), _norm(p[:qd])
def pmonic(p): return tuple(a/p[-1] for a in p) if p else p
def pgcd(p, q):
    p, q = _norm(p), _norm(q)
    while q:
        _, r = pdivmod(p, q); p, q = q, r
    return pmonic(p)
def peval(p, x):
    r = Fr(0)
    for a in reversed(p): r = r*x + a
    return r

class R:
    __slots__ = ('n', 'd')
    def __init__(self, n, d=(Fr(1),)):
        n, d = _norm(n), _norm(d)
        if not n: self.n, self.d = (), (Fr(1),); return
        g = pgcd(n, d)
        if len(g) > 1: n, _ = pdivmod(n, g); d, _ = pdivmod(d, g)
        lc = d[-1]; self.n = tuple(a/lc for a in n); self.d = tuple(a/lc for a in d)
    @staticmethod
    def c(v): return R((Fr(v),))
    @staticmethod
    def x(): return R((Fr(0), Fr(1)))
    def __add__(s, o): o = o if isinstance(o, R) else R.c(o); return R(padd(pmul(s.n, o.d), pmul(o.n, s.d)), pmul(s.d, o.d))
    __radd__ = __add__
    def __neg__(s): return R(pneg(s.n), s.d)
    def __sub__(s, o): return s + (-(o if isinstance(o, R) else R.c(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o): o = o if isinstance(o, R) else R.c(o); return R(pmul(s.n, o.n), pmul(s.d, o.d))
    __rmul__ = __mul__
    def __truediv__(s, o): o = o if isinstance(o, R) else R.c(o); return R(pmul(s.n, o.d), pmul(s.d, o.n))
    def __rtruediv__(s, o): return R.c(o) / s if not isinstance(o, R) else o / s
    def iszero(s): return not s.n
    def __call__(s, x): return peval(s.n, Fr(x)) / peval(s.d, Fr(x))
    def __repr__(s):
        def ps(p):
            terms = []
            for i, a in enumerate(p):
                if a == 0: continue
                terms.append(f"{a}" + ("" if i == 0 else ("*B" if i == 1 else f"*B^{i}")))
            return " + ".join(terms) if terms else "0"
        return f"({ps(s.n)})/({ps(s.d)})" if s.d != (Fr(1),) else f"({ps(s.n)})"

def solve_linear(A, b, zero=lambda v: v == 0):
    """Gauss-Jordan over a field given as Python objects supporting + - * /."""
    n = len(A); M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if not zero(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and not zero(M[r][col]):
                f = M[r][col]; M[r] = [M[r][j] - f*M[col][j] for j in range(n+1)]
    return [M[i][n] for i in range(n)]
