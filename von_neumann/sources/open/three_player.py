"""The three-player model of Krityakierne, Thanatipanonda and Zeilberger on the cards 0..n-1, dealt without
replacement: each player antes 1; the first player checks (the highest card wins the pot) or bets b; the second
and third players then call (adding b) or fold, without seeing each other's decision. Net payments: after a
check, +2 to the highest card and -1 to the others; after a bet, +2 to the first player if both fold; if one
calls, b+2 to the higher of the first player and the caller, -(b+1) to the lower and -1 to the folder; if both
call, 2b+2 to the highest and -(b+1) to the others.
Threshold profiles: the first player bets iff x < al or x >= be; the second calls iff y >= u, the third iff z >= w.
check_brute: exact check over all deals (numpy, small n); gains: per-card gains by counting (any n)."""
import numpy as np


def payoff_tables(n, b):
    """pay[i][a1][a2][a3] = array (x, y, z) of player i's net payment, zero where cards coincide."""
    x, y, z = np.meshgrid(np.arange(n), np.arange(n), np.arange(n), indexing='ij')
    valid = (x != y) & (x != z) & (y != z)
    mx = np.maximum(np.maximum(x, y), z)
    T = {}
    for a1 in (0, 1):
        for a2 in (0, 1):
            for a3 in (0, 1):
                p = [None]*3
                if not a1:
                    p = [np.where(c == mx, 2, -1) for c in (x, y, z)]
                elif not a2 and not a3:
                    p = [np.full(x.shape, 2), np.full(x.shape, -1), np.full(x.shape, -1)]
                elif a2 and not a3:
                    p = [np.where(x > y, b + 2, -(b + 1)), np.where(x > y, -(b + 1), b + 2), np.full(x.shape, -1)]
                elif a3 and not a2:
                    p = [np.where(x > z, b + 2, -(b + 1)), np.full(x.shape, -1), np.where(x > z, -(b + 1), b + 2)]
                else:
                    p = [np.where(c == mx, 2*b + 2, -(b + 1)) for c in (x, y, z)]
                for i in range(3):
                    T[(i, a1, a2, a3)] = np.where(valid, p[i], 0).astype(np.int64)
    return T


def check_brute(n, b, S1, S2, S3, T=None):
    """S1, S2, S3: boolean vectors (bet, call, call). Returns (equilibrium?, totals of the three players)."""
    T = T or payoff_tables(n, b)
    m = [np.array(S, dtype=np.int64) for S in (S1, S2, S3)]
    sel = lambda v, a: v if a else 1 - v
    val = {}
    for a1 in (0, 1):      # first player's payoff with card x and action a1
        val[(0, a1)] = sum(np.einsum('xyz,y,z->x', T[(0, a1, a2, a3)], sel(m[1], a2), sel(m[2], a3))
                           for a2 in (0, 1) for a3 in (0, 1))
    for a2 in (0, 1):
        val[(1, a2)] = sum(np.einsum('xyz,x,z->y', T[(1, a1, a2, a3)], sel(m[0], a1), sel(m[2], a3))
                           for a1 in (0, 1) for a3 in (0, 1))
    for a3 in (0, 1):
        val[(2, a3)] = sum(np.einsum('xyz,x,y->z', T[(2, a1, a2, a3)], sel(m[0], a1), sel(m[1], a2))
                           for a1 in (0, 1) for a2 in (0, 1))
    ok = True
    tot = []
    for i in range(3):
        own = np.where(m[i] == 1, val[(i, 1)], val[(i, 0)])
        other = np.where(m[i] == 1, val[(i, 0)], val[(i, 1)])
        ok &= bool(np.all(own >= other))
        tot.append(int(own.sum()))
    return ok, tot


def profile(n, al, be, u, w):
    S1 = [x < al or x >= be for x in range(n)]
    S2 = [y >= u for y in range(n)]
    S3 = [z >= w for z in range(n)]
    return S1, S2, S3


def gains(n, b, al, be, u, w):
    """Per-card gains by counting, for 1 <= al < u <= w < be <= n-1 (u = g2, w = g3):
    D1[x] = bet - check for the first player, G2[y] and G3[z] = call - fold for the second and third."""
    def cnt(lo, hi, excl=()):
        lo, hi = max(lo, 0), min(hi, n)
        return max(0, hi - lo) - sum(1 for e in excl if lo <= e < hi)
    D1 = []
    for x in range(n):
        check = 3*x*(x - 1) - (n - 1)*(n - 2)
        bet = 0
        # (y, z) with y != z, both != x; P2 calls iff y >= u, P3 iff z >= w
        # both fold
        F2, F3 = (0, u), (0, w)
        K2, K3 = (u, n), (w, n)
        def pairs(A, B, excl):     # ordered pairs y in A, z in B, y != z, neither in excl
            ov = (max(A[0], B[0]), min(A[1], B[1]))
            return cnt(*A, excl)*cnt(*B, excl) - cnt(*ov, excl)
        bet += 2*pairs(F2, F3, (x,))
        # P2 calls, P3 folds: y < x -> b+2, y > x -> -(b+1)
        lo2 = (u, min(x, n)); hi2 = (max(u, x + 1), n)
        bet += (b + 2)*pairs(lo2, F3, (x,)) - (b + 1)*pairs(hi2, F3, (x,))
        lo3 = (w, min(x, n)); hi3 = (max(w, x + 1), n)
        bet += (b + 2)*pairs(F2, lo3, (x,)) - (b + 1)*pairs(F2, hi3, (x,))
        both = pairs(K2, K3, (x,))
        low = pairs(lo2, lo3, (x,))
        bet += (2*b + 2)*low - (b + 1)*(both - low)
        D1.append(bet - check)

    def G(y, mythr, other):     # gain of calling over folding with card y, the other caller's threshold `other`
        tot = 0
        S1 = [x for x in (range(0, al)) if x != y] + [x for x in range(be, n) if x != y]
        for x in S1:
            if x > y:
                tot += -b*(n - 2)
            else:
                f = cnt(0, other, (x, y))
                below = cnt(other, y, (x,))
                above = cnt(max(other, y + 1), n, (x,))
                tot += (b + 3)*f + (2*b + 3)*below - b*above
        return tot
    G2 = [G(y, u, w) for y in range(n)]
    G3 = [G(z, w, u) for z in range(n)]
    return D1, G2, G3


def is_equilibrium(n, b, al, be, u, w):
    D1, G2, G3 = gains(n, b, al, be, u, w)
    ok1 = all((D1[x] >= 0) if (x < al or x >= be) else (D1[x] <= 0) for x in range(n))
    ok2 = all((G2[y] >= 0) if y >= u else (G2[y] <= 0) for y in range(n))
    ok3 = all((G3[z] >= 0) if z >= w else (G3[z] <= 0) for z in range(n))
    return ok1 and ok2 and ok3


def bet_total(n, b, x, u, w):
    """The first player's total from betting with the card x when the callers' thresholds are u <= w (counting)."""
    D1 = None
    def cnt(lo, hi, excl=()):
        lo, hi = max(lo, 0), min(hi, n)
        return max(0, hi - lo) - sum(1 for e in excl if lo <= e < hi)
    def pairs(A, B):
        ov = (max(A[0], B[0]), min(A[1], B[1]))
        return cnt(*A, (x,))*cnt(*B, (x,)) - cnt(*ov, (x,))
    F2, F3, K2, K3 = (0, u), (0, w), (u, n), (w, n)
    lo2, hi2, lo3, hi3 = (u, x), (max(u, x + 1), n), (w, x), (max(w, x + 1), n)
    both, low = pairs(K2, K3), pairs(lo2, lo3)
    return (2*pairs(F2, F3) + (b + 2)*(pairs(lo2, F3) + pairs(F2, lo3)) - (b + 1)*(pairs(hi2, F3) + pairs(F2, hi3))
            + (2*b + 2)*low - (b + 1)*(both - low))


def D(n, b, x, u, w):
    return bet_total(n, b, x, u, w) - 3*x*(x - 1) + (n - 1)*(n - 2)


def conditions(n, b, al, be, u, w):
    """The conditions of the theorem, for 1 <= al < u <= w < be <= n-1."""
    if not (1 <= al < u <= w < be <= n - 1):
        return False
    Q = lambda g: (b + 3)*(g - 2) - b*(n - g)
    if w == u:
        Gc = al*Q(w) - b*(n - 2)*(n - be)
        if not (-al*(2*b + 3) <= Gc <= min(0, Q(w))):
            return False
    elif w == u + 1:
        if al*Q(w) != b*(n - 2)*(n - be):
            return False
    else:
        return False
    return (D(n, b, al - 1, u, w) >= 0 >= D(n, b, al, u, w) and D(n, b, u, u, w) <= 0 and
            (w == u or D(n, b, w, u, w) <= 0) and D(n, b, be - 1, u, w) <= 0 <= D(n, b, be, u, w))


# ---------------------------------------------------------------- the theorem (callers with the same threshold)
def Dsym(n, b, x, g):
    """The first player's gain from betting rather than checking with the card x, callers' threshold g."""
    if x < g:
        return (b + 3)*(g - 1)*(g - 2) - b*(n - 1)*(n - 2) - 3*x*(x - 1)
    return b*((x - 1)*(3*x - 2*g) - (n - 1)*(n - 2))


def theorem_conditions(n, b, al, be, g):
    """Conditions (i)-(iii) of the theorem for 1 <= al < g < be <= n-1."""
    if not (1 <= al < g < be <= n - 1):
        return False
    Q = (b + 3)*(g - 2) - b*(n - g)
    G = al*Q - b*(n - 2)*(n - be)
    return (Dsym(n, b, al - 1, g) >= 0 >= Dsym(n, b, al, g) and Dsym(n, b, be - 1, g) <= 0 <= Dsym(n, b, be, g)
            and -(2*b + 3)*al <= G <= min(0, Q))


def first_total(n, b, al, be, g):
    """The first player's total over all n(n-1)(n-2) deals (the checks sum to zero)."""
    K = (b + 3)*(g - 1)*(g - 2) - b*(n - 1)*(n - 2)
    hi = sum((x - 1)*(3*x - 2*g) - (n - 1)*(n - 2) for x in range(be, n))
    return al*K - al*(al - 1)*(al - 2) + b*hi


def scan(n, b):
    """All (al, be, g) with 1 <= al < g < be <= n-1 satisfying the conditions, by solving (i) and (ii) for al and
    be at every g (D is decreasing in x below g and increasing above)."""
    from math import isqrt
    out = []
    for g in range(2, n - 1):
        K = (b + 3)*(g - 1)*(g - 2) - b*(n - 1)*(n - 2)
        if K < 0:
            continue                       # D(0) < 0: no bluffs, al >= 1 impossible
        # al: D(al-1) >= 0 >= D(al), i.e. 3(al-1)(al-2) <= K <= 3 al (al-1)
        x0 = (1 + isqrt(1 + 4*K//3)) // 2
        als = [a for a in range(max(1, x0 - 2), x0 + 3) if a < g and
               Dsym(n, b, a - 1, g) >= 0 >= Dsym(n, b, a, g)]
        # be: D(be-1) <= 0 <= D(be), be-1 >= g; (x-1)(3x-2g) = (n-1)(n-2) at the crossing
        c = (n - 1)*(n - 2)
        lo, hi = g + 1, n - 1
        while lo < hi:                     # least x >= g+1 with D(x) >= 0
            mid = (lo + hi)//2
            if Dsym(n, b, mid, g) >= 0:
                hi = mid
            else:
                lo = mid + 1
        bes = [x for x in (lo, lo + 1) if g < x <= n - 1 and Dsym(n, b, x - 1, g) <= 0 <= Dsym(n, b, x, g)]
        for al in als:
            for be in bes:
                if theorem_conditions(n, b, al, be, g):
                    out.append((al, be, g))
    return out


def scan_asym(n, b):
    """Profiles with thresholds g2 = w-1 < g3 = w that satisfy al*Q(w) = b(n-2)(n-be) exactly, with al and be the
    first player's block boundaries (D decreases below g2 and increases from g3 on); each is checked directly."""
    out = []
    for w in range(3, n - 1):
        u = w - 1
        Qw = (b + 3)*(w - 2) - b*(n - w)
        K = (b + 3)*(u - 1)*(w - 2) - b*(n - 1)*(n - 2)        # D(x) = K - 3x(x-1) for x < u
        als = [a for a in range(1, u) if K - 3*(a - 1)*(a - 2) >= 0 >= K - 3*a*(a - 1)]
        lo, hi = w + 1, n - 1
        while lo < hi:
            mid = (lo + hi)//2
            if D(n, b, mid, u, w) >= 0:
                hi = mid
            else:
                lo = mid + 1
        bes = [x for x in (lo - 1, lo, lo + 1) if w < x <= n - 1 and D(n, b, x - 1, u, w) <= 0 <= D(n, b, x, u, w)]
        for al in als:
            for be in bes:
                if al*Qw == b*(n - 2)*(n - be) and is_equilibrium(n, b, al, be, u, w):
                    out.append((al, be, u, w))
    return out
