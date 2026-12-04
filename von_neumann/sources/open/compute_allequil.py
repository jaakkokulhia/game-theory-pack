import random
from fractions import Fraction as Fr
import allequil as AE
from general import solution, all_plans
random.seed(11)

def kappa_steps(lo, hi, c, lam):
    """call density on [lo,hi]: lam*(1 on [w,hi]) + (1-lam)*c, w = hi - c (hi - lo); satisfies the right-end condition."""
    w = hi - c*(hi - lo)
    return [(lo, w, (1-lam)*c), (w, hi, lam + (1-lam)*c)]

def build_sigma(sol, S, lam, split, bad=None):
    K = sol['K']; t, be = sol['t'], sol['be']
    last = lambda j: 'F' if 2*j+1 <= K else '-'
    st = []
    # level 1: region [0,beta1): fold/bluff ; [beta1,t1): fold/call/bluff
    c1 = Fr(1)/S[1]
    ks = kappa_steps(be[1], t[1], c1, lam)
    if bad == 'shift':            # move the calls down: violates the right-end condition
        d = (ks[1][1] - ks[1][0])/3
        ks = [(be[1], t[1] - d, Fr(1)/S[1]*(t[1]-be[1])/(t[1]-be[1]-d)), (t[1] - d, t[1], Fr(0))]
    bl2 = sol['be'][2] if K >= 2 else Fr(0)
    if bad == 'bluff': bl2 *= Fr(11, 10)
    b_low = min(bl2*split, be[1]); b_high = bl2 - b_low
    st.append((Fr(0), be[1], {('F',): 1 - b_low/be[1], ('R', 1, last(1)): b_low/be[1]} if K >= 2 else {('F',): Fr(1)}))
    tot_free = sum((1 - k)*(h - l) for l, h, k in ks)
    for l, h, k in ks:
        bd = (1 - k)*b_high/tot_free if K >= 2 else Fr(0)
        mix = {('K',): k, ('F',): 1 - k - bd}
        if K >= 2: mix[('R', 1, last(1))] = bd
        st.append((l, h, mix))
    if K == 1:
        st.append((t[1], Fr(1), {('K',): Fr(1)})); return st
    st.append((t[1], t[2], {('K',): Fr(1)}))
    if K == 2:
        st.append((t[2], Fr(1), {('R', 1, '-'): Fr(1)})); return st
    # K == 3: level 3 continuation for value raisers: call density on (t2,t3), call above t3
    for l, h, k in kappa_steps(t[2], t[3], S[2]/S[3], lam):
        st.append((l, h, {('R', 1, 'K'): k, ('R', 1, 'F'): 1 - k}))
    st.append((t[3], Fr(1), {('R', 1, 'K'): Fr(1)}))
    return st

def build_rho(sol, S, lam, split, bad=None):
    K = sol['K']; t, be = sol['t'], sol['be']
    st = [(Fr(0), be[1], {('B', 0, 'F' if K >= 2 else '-'): Fr(1)}), (be[1], t[1], {('C',): Fr(1)})]
    if K == 1:
        st.append((t[1], Fr(1), {('B', 0, '-'): Fr(1)})); return st
    ks = kappa_steps(t[1], t[2], S[1]/S[2], lam)
    if bad == 'shift':
        d = (ks[1][1] - ks[1][0])/3
        tot = S[1]/S[2]*(t[2]-t[1])
        ks = [(t[1], t[2] - d, tot/(t[2]-t[1]-d)), (t[2] - d, t[2], Fr(0))]
    if K == 2:
        for l, h, k in ks: st.append((l, h, {('B', 0, 'K'): k, ('B', 0, 'F'): 1 - k}))
        st.append((t[2], Fr(1), {('B', 0, 'K'): Fr(1)})); return st
    # K == 3: bluff re-raises ('B',1,'-') of measure beta3 from [0,beta1) and the non-calling part of (t1,t2)
    b3 = sol['be'][3]*(Fr(11, 10) if bad == 'bluff' else 1)
    b_low = min(b3*split, be[1]); b_high = b3 - b_low
    st[0] = (Fr(0), be[1], {('B', 0, 'F'): 1 - b_low/be[1], ('B', 1, '-'): b_low/be[1]})
    tot_free = sum((1 - k)*(h - l) for l, h, k in ks)
    for l, h, k in ks:
        bd = (1 - k)*b_high/tot_free
        st.append((l, h, {('B', 0, 'K'): k, ('B', 1, '-'): bd, ('B', 0, 'F'): 1 - k - bd}))
    st.append((t[2], t[3], {('B', 0, 'K'): Fr(1)}))
    st.append((t[3], Fr(1), {('B', 1, '-'): Fr(1)}))
    return st

res = {'ok': 0, 'bad': 0}; nmem = 0; nvio = 0
for stakes in ([1, 3, 5], [1, 3, 9], [1, 2, 3], [1, 3, 5, 7], [1, 2, 6, 7], [1, 3, 9, 27]):
    S = [Fr(x) for x in stakes]; AE.S = S; sol = solution(S); V = sol['value']; K = sol['K']
    P1plans, P2plans = all_plans(K)
    for trial in range(4):
        lam = Fr(random.randint(0, 10), 10); split = Fr(random.randint(0, 10), 10)
        sig = build_sigma(sol, S, lam, split)
        v1 = AE.br_value(1, sig, P1plans)              # P1's best reply value against sigma
        rho = build_rho(sol, S, lam, split)
        v2 = AE.br_value(2, rho, P2plans)
        good = (v1 == V) and (v2 == -V); nmem += 1
        res['ok' if good else 'bad'] += 1
        if not good: print("member fails", stakes, lam, split, float(v1), float(v2), float(V))
    for bad in ('shift', 'bluff'):
        if K == 1 and bad == 'bluff': continue
        sig = build_sigma(sol, S, Fr(1, 2), Fr(1, 2), bad); v1 = AE.br_value(1, sig, P1plans)
        rho = build_rho(sol, S, Fr(1, 2), Fr(1, 2), bad) if not (bad == 'bluff' and K == 2) else None
        v2 = AE.br_value(2, rho, P2plans) if rho else None
        nvio += 1; exploit1 = v1 > V; exploit2 = (v2 > -V) if rho else True
        res['ok' if (exploit1 and exploit2) else 'bad'] += 1
        print(stakes, bad, "P1 gains vs violating sigma:", float(v1 - V), " P2 gains vs violating rho:", float(v2 + V) if rho else None)
assert res['bad'] == 0
import json
json.dump(dict(members=nmem, violators=nvio, stakes=6), open('data/allequil.json', 'w'))
print(res)
