from fractions import Fraction as Fr
class Lin:
    """Affine expression sum c[v]*v + k with Fraction coefficients."""
    __slots__ = ('c', 'k')
    def __init__(self, c=None, k=Fr(0)): self.c = {v: x for v, x in (c or {}).items() if x != 0}; self.k = Fr(k)
    @staticmethod
    def var(v): return Lin({v: Fr(1)})
    @staticmethod
    def const(k): return Lin({}, k)
    def __add__(s, o):
        c = dict(s.c)
        for v, x in o.c.items(): c[v] = c.get(v, Fr(0)) + x
        return Lin(c, s.k + o.k)
    def __sub__(s, o): return s + o*(-1)
    def __mul__(s, a): a = Fr(a); return Lin({v: x*a for v, x in s.c.items()}, s.k*a)
    def ev(s, vals): return s.k + sum(x*vals[v] for v, x in s.c.items())
