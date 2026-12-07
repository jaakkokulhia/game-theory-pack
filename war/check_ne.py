"""Exact check of Theorem 10: for V > 1 and alpha*V not an integer, the support pairs carrying a Nash equilibrium
are the symmetric one and the concession pairs ({0}, S) and (S, {0}) with S a subset of {1..x}."""
import itertools, json, sys, time
from fractions import Fraction as F
from exact_lp import strictly_supported_mix
from woa_complete_core import u, closed_form

def ne_support_pairs(V, a, x):
    n = x + 1; A = [[u(V, a, t, s) for s in range(n)] for t in range(n)]
    sups = [S for k in range(1, n + 1) for S in itertools.combinations(range(n), k)]
    ok_rows = {}
    out = []
    for S1 in sups:
        for S2 in sups:
            if not strictly_supported_mix(A, S1, S2, n): continue          # player 2's q on S2 makes S1 optimal
            if not strictly_supported_mix(A, S2, S1, n): continue          # player 1's p on S1 makes S2 optimal
            out.append((S1, S2))
    return out

if __name__ == "__main__":
    t0 = time.time(); res = []
    for a in (F(0), F(1, 2)):
        for x in range(1, int(sys.argv[1]) + 1):
            for V in (F(3, 2), F(7, 3), F(13, 4), F(9, 2)):
                if (a * V).denominator == 1: continue
                pairs = ne_support_pairs(V, a, x)
                p, supp, val = closed_form(V, a, x)
                for S1, S2 in pairs:
                    ok = (list(S1) == supp and list(S2) == supp) or (S1 == (0,) and 0 not in S2) or (S2 == (0,) and 0 not in S1)
                    assert ok, (a, x, V, S1, S2)
                conc = sum(1 for S1, S2 in pairs if S1 == (0,) or S2 == (0,))
                res.append({"alpha": str(a), "x": x, "V": str(V), "pairs": len(pairs), "concession_pairs": conc})
                print("alpha=%s x=%d V=%s: %d support pairs, all symmetric or concession" % (a, x, V, len(pairs)), flush=True)
    json.dump({"rows": res, "seconds": round(time.time() - t0, 1)}, open("check_ne.json", "w"), indent=1)
    print("done in %.1f s" % (time.time() - t0))
