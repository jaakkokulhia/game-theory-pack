"""Verification program for the war of attrition with discrete private values (Section 8).

Two bidders; values independent and uniform on {0..x} (S = x+1 values); bids in {0..y}, y >= x.  The higher bid
wins the object; the winner pays the losing bid, the loser its own bid; at a tie both pay the bid and the object goes
to each with probability theta: rule R (theta = 1/2) or to neither, rule N (theta = 0).  Payoffs are multiplied by
2S so that all arithmetic is in integers.

Checks
 1. Symmetric pure equilibria among all maps {0..x} -> {0..y}, x <= 4, y <= x+3 (both rules).
 2. Symmetric pure equilibria among nondecreasing maps, x <= 8, x <= y <= x+4 (both rules).
 3. Rule R: the dynamic programme over block structures (necessary conditions T1-T3) bounds the cap y by
    ybar(x) < x for 4 <= x <= XDP; for x <= 3, the bound and an exhaustive search over x <= y <= ybar(x).
 4. Rule R: the threshold of the analytic argument (x >= 25).
 5. All pure equilibria with nondecreasing bids for x <= XALL, y in {x, x+1}: the conceding bidder.
 6. The concession equilibria of Proposition 14 for x <= 30, y <= x+5.
Writes private.json; stops with an error if a check fails.
"""
import itertools, json, math, sys, time
import numpy as np

T0 = time.time()
XDP = int(sys.argv[1]) if len(sys.argv) > 1 else 300
XALL = int(sys.argv[2]) if len(sys.argv) > 2 else 6
res = {}

def tables(x, y, rule):
    """P[r, v, b] = 2 * payoff of value v bidding b against a rival bid r (integers)."""
    r = np.arange(y + 1)[:, None, None]; v = np.arange(x + 1)[None, :, None]; b = np.arange(y + 1)[None, None, :]
    tie = (v if rule == 'R' else 0) - 2 * b
    return np.where(r < b, 2 * (v - r), np.where(r > b, -2 * b, tie)).astype(np.int64)

def is_sym_eq(P, beta):
    T = P[list(beta)].sum(axis=0)               # (x+1, y+1): 2S * expected payoff against beta
    return bool(np.all(T[np.arange(len(beta)), list(beta)] == T.max(axis=1)))

# ---------------------------------------------------------------- 1. all maps, small x
found1 = {}
for rule in ('R', 'N'):
    for x in range(1, 5):
        for y in range(x, x + 4):
            P = tables(x, y, rule)
            eqs = [b for b in itertools.product(range(y + 1), repeat=x + 1) if is_sym_eq(P, b)]
            found1["%s,%d,%d" % (rule, x, y)] = [''.join(map(str, b)) for b in eqs]
expected = {"R,1,1": ["01"], "R,2,2": ["002"], "R,3,3": ["0013"], "N,1,1": ["01"]}
for k, v in found1.items():
    assert v == expected.get(k, []), (k, v)
res["check1"] = found1
print("1. symmetric pure equilibria among all maps (x <= 4):", {k: v for k, v in found1.items() if v}, flush=True)

# ---------------------------------------------------------------- 2. nondecreasing maps
cnt2 = 0
for rule in ('R', 'N'):
    for x in range(1, 9):
        for y in range(x, x + 5):
            P = tables(x, y, rule)
            eqs = [b for b in itertools.combinations_with_replacement(range(y + 1), x + 1) if is_sym_eq(P, b)]
            assert [''.join(map(str, b)) for b in eqs] == expected.get("%s,%d,%d" % (rule, x, y), []), (rule, x, y, eqs)
            cnt2 += 1
res["check2_cases"] = cnt2
print("2. nondecreasing maps: no other symmetric pure equilibrium for x <= 8, y <= x+4 (%d cases)" % cnt2, flush=True)

# ---------------------------------------------------------------- 3. the dynamic programme (rule R)
def ybar(S):
    """largest sum of gaps over block structures satisfying T1-T3; None if no structure with two or more blocks."""
    best = {(n0, n0): 0 for n0 in range(1, S + 1)}
    top = None
    for N in range(1, S + 1):
        for last in range(1, N + 1):
            cur = best.get((N, last))
            if cur is None: continue
            if N == S:
                if last < S: top = cur if top is None else max(top, cur)
                continue
            G = S - N
            for n in range(1, S - N + 1):
                s = last + n
                gmin = max(-(-(N - 1) * s // (2 * G)), 1); gmax = (N * s) // (2 * G)      # slope condition T1 / T3
                if gmin > gmax: continue
                if gmax >= 2 and (N - 1) * last <= 2 * G and N * n >= 2 * G:            # free-bid conditions T2
                    g = gmax
                elif gmin <= 1:                                                          # gap 1 (T1 is the slope bound)
                    g = 1
                else:
                    continue
                key = (N + n, n)
                if best.get(key, -1) < cur + g: best[key] = cur + g
    return top

yb = {}
for x in range(1, XDP + 1):
    yb[x] = ybar(x + 1)
for x in range(4, XDP + 1):
    assert yb[x] is not None and yb[x] < x, (x, yb[x])
res["ybar_small"] = {str(x): yb[x] for x in range(1, 26)}
res["ybar_max_ratio"] = max(yb[x] / x for x in range(4, XDP + 1))
res["XDP"] = XDP
# x <= 3: search the caps x <= y <= ybar(x) exhaustively
for x in range(1, 4):
    for y in range(x, yb[x] + 1):
        P = tables(x, y, 'R')
        eqs = [''.join(map(str, b)) for b in itertools.product(range(y + 1), repeat=x + 1) if is_sym_eq(P, b)]
        assert eqs == expected.get("R,%d,%d" % (x, y), []), (x, y, eqs)
print("3. rule R: ybar(x) < x for 4 <= x <= %d; ybar for x <= 12: %s" % (XDP, [yb[x] for x in range(1, 13)]), flush=True)

# ---------------------------------------------------------------- 4. the threshold of the analytic argument
# q(a) = a^2 + 3(S-1)a - 2S(S-1) >= 0 (top value prefers the cap to 0) and q((S+3)/2) = (-S^2 + 26S - 9)/4 < 0 for S >= 26
for S in range(26, 20001):
    # 4 q((S+3)/2) = (S+3)^2 + 6(S-1)(S+3) - 8S(S-1) = -S^2 + 26S - 9, in integers
    assert (S + 3) ** 2 + 6 * (S - 1) * (S + 3) - 8 * S * (S - 1) == -S * S + 26 * S - 9
    assert -S * S + 26 * S - 9 < 0 and 3 * (S + 3) < 4 * S
assert -25 * 25 + 26 * 25 - 9 > 0          # S = 25 fails: the computation covers x <= 24
res["threshold_x"] = 25
print("4. analytic argument applies for x >= 25 (S >= 26); the dynamic programme covers 4 <= x <= %d" % XDP, flush=True)

# ---------------------------------------------------------------- 5. all pure equilibria, nondecreasing bids
def all_pure(x, y, rule):
    P = tables(x, y, rule); out = []
    funcs = list(itertools.combinations_with_replacement(range(y + 1), x + 1))
    for b2 in funcs:
        T = P[list(b2)].sum(axis=0)
        best = [np.flatnonzero(T[v] == T[v].max()) for v in range(x + 1)]
        for b1 in itertools.product(*best):
            if any(b1[i] > b1[i + 1] for i in range(x)): continue
            T1 = P[list(b1)].sum(axis=0)
            if all(T1[v, b2[v]] == T1[v].max() for v in range(x + 1)):
                out.append((tuple(int(c) for c in b1), tuple(b2)))
    return out

rows5 = []
for rule in ('R', 'N'):
    for x in range(1, XALL + 1):
        for y in (x, x + 1):
            eqs = all_pure(x, y, rule)
            def concedes(b):            # all values below x bid 0, and the value x bids at most 2 (rule N) or 0 (rule R)
                return all(c == 0 for c in b[:-1]) and (b[-1] <= 2 if rule == 'N' else b[-1] == 0)
            def concedes_R(b): return all(c == 0 for c in b)
            if rule == 'R' and x >= 4:
                assert all(concedes_R(b1) or concedes_R(b2) for b1, b2 in eqs), (rule, x, y)
            if rule == 'N' and x >= 2:
                assert all(concedes(b1) or concedes(b2) for b1, b2 in eqs), (rule, x, y)
            sym = sum(1 for b1, b2 in eqs if b1 == b2)
            rows5.append({"rule": rule, "x": x, "y": y, "equilibria": len(eqs), "symmetric": sym})
res["check5"] = rows5; res["XALL"] = XALL
print("5. all pure equilibria for x <= %d: one bidder concedes (R: x >= 4, N: x >= 2)" % XALL, flush=True)

# ---------------------------------------------------------------- 6. the concession equilibria
cnt6 = 0
for rule in ('R', 'N'):
    for x in range(1, 31):
        for y in range(x, x + 6):
            P = tables(x, y, rule)
            b1 = [0] + [y] * x; b2 = [0] * (x + 1)
            T1 = P[b2].sum(axis=0); T2 = P[b1].sum(axis=0)
            assert all(T1[v, b1[v]] == T1[v].max() for v in range(x + 1))
            assert all(T2[v, b2[v]] == T2[v].max() for v in range(x + 1))
            cnt6 += 1
res["check6_cases"] = cnt6
print("6. concession equilibria verified in %d games" % cnt6, flush=True)
res["seconds"] = round(time.time() - T0, 1)
json.dump(res, open("private.json", "w"), indent=1)
print("all checks passed in %.1f s" % res["seconds"])
