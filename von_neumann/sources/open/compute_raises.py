"""Item 4: alternating bids with raises. Writes data/raises.json."""
import json, math, random, sys
from fractions import Fraction as Fr
from math import lcm
from general import solution, verify

def value_cf(s):
    """Value d_1/(sigma_1^2 (1+g_1) + d_1) from the continued fraction."""
    K = len(s) - 1
    d = [None] + [s[l]-s[l-1] for l in range(1, K+1)]; sg = [None] + [s[l-1]+s[l] for l in range(1, K+1)]
    g = 0
    for l in range(K-1, 0, -1):
        g = (s[l]**2*d[l+1]/(d[l]*sg[l+1]**2)) / (1 + g)
    return d[1] / (sg[1]**2*(1 + g) + d[1])

out = {}
# 1. exact verification of the equilibrium for many stake sequences
random.seed(5); tests = []
for K in range(1, 8):
    tests.append([Fr(1) + l*Fr(2) for l in range(K+1)])
    tests.append([Fr(1) + l*Fr(1, 3) for l in range(K+1)])
    tests.append([Fr(3)**l for l in range(K+1)])
    for _ in range(6):
        st = [Fr(1)]
        for l in range(K): st.append(st[-1] + Fr(random.randint(1, 60), random.randint(1, 12)))
        tests.append(st)
nver = 0
for st in tests:
    good, val, sol = verify(st)
    assert good and val == sol['value'] == value_cf(st)
    nver += 1
out['verified'] = nver; out['Kmax'] = 7
# 2. limit betting
lim = {}
for B in (Fr(1), Fr(2)):
    Vk = [value_cf([1 + l*B for l in range(k+2)]) for k in range(0, 41)]
    Vinf = Vk[40]
    lim[str(B)] = dict(exact=[str(v) for v in Vk[:4]], dec=[float(v) for v in Vk[:7]], inf=float(Vinf),
                       ratios=[float((Vk[k+1]-Vinf)/(Vk[k]-Vinf)) for k in range(4, 12)])
out['limit'] = lim
out['rate'] = 3 - 2*math.sqrt(2)
# 3. pot limit: s_l = 3^l
Vp = [value_cf([Fr(3)**l for l in range(k+2)]) for k in range(0, 41)]
out['pot'] = dict(exact=[str(v) for v in Vp[:4]], inf=float(Vp[40]), closed=(2*math.sqrt(7)-5)/3)
assert abs(out['pot']['inf'] - out['pot']['closed']) < 1e-14
# 4. cut points of the limit game with B = 2 and two raises (exact)
sol = solution([Fr(1), Fr(3), Fr(5), Fr(7)])
out['two_raises_B2'] = {k: [str(v) for v in sol[k][1:sol['K']+1]] for k in ('t', 'c')}
out['two_raises_B2']['beta'] = [str(v) for v in sol['be'][1:sol['K']+1]]
json.dump(out, open('data/raises.json', 'w'), indent=1)
print(json.dumps(out)[:1500])
