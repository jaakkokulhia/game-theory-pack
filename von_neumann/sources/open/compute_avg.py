"""Item 1: the averaged strategy. Writes data/avg.json."""
import json, math
from fractions import Fraction as Fr
from avg_core import loss_brute, loss_formula

pairs = [(3,1),(2,1),(3,2),(5,2),(7,3),(4,1),(5,4),(10,1),(11,10),(7,2),(9,4)]
SMAX = 160
checked = bad = bestbad = zerobad = 0
for a, b in pairs:
    for S in range(1, SMAX+1):
        Ls = []
        for k in range(S+1):
            lb = loss_brute(S, a, b, k); checked += 1
            if lb != loss_formula(S, a, b, k): bad += 1
            Ls.append(lb)
        m = min(Ls); best = {k for k in range(S+1) if Ls[k] == m}
        fl = ((a-b)*S)//a; ce = -((-(a-b)*S)//a)
        if not best & {fl, ce}: bestbad += 1
        for k in range(S+1):
            if (Ls[k] == 0) != ((a*k == (a-b)*S) or (k == 0 and (a-b)*S <= a)): zerobad += 1
assert bad == bestbad == zerobad == 0

def sl_best(S, a, b):
    """S times the smallest loss (closed form, exact for whole a, b)."""
    fl = ((a-b)*S)//a; ce = -((-(a-b)*S)//a)
    return min(S*loss_formula(S, a, b, fl), S*loss_formula(S, a, b, ce)), fl, ce

rows = []
for (a, b, S) in [(3,1,1600),(3,1,1601),(3,1,1602),(2,1,1001),(2,1,1000),(5,2,997)]:
    v, fl, ce = sl_best(S, a, b)
    f = Fr((a-b)*S, a) - fl
    phi = Fr(a-b, a+b)*min(b*f, a*(1-f))
    near = S*loss_formula(S, a, b, round(Fr((a-b)*S, a)))
    rows.append(dict(a=a, b=b, S=S, floor=fl, exact=str(v), dec=float(v), phi=float(phi), near=float(near)))

# irrational ratio a/b = 1 + sqrt 5 (floating point, closed form)
a, b = 1 + math.sqrt(5), 1.0
c = (a-b)/a; vals = []
for S in range(50, 2001):
    fl = math.floor(c*S); f = c*S - fl
    L1 = a*b*fl*f/((a+b)*S)                    # S * loss with cut floor(cS)
    L2 = a*a*(fl+1)*(1-f)/((a+b)*S)            # S * loss with cut ceil(cS)
    vals.append((min(L1, L2), S))
phimax = a*b*(a-b)/(a+b)**2
out = dict(pairs=len(pairs), smax=SMAX, checked=checked, rows=rows,
           phi_max=phimax, irr_max=max(vals)[0], irr_max_at=max(vals)[1], irr_min=min(vals)[0])
json.dump(out, open('data/avg.json', 'w'), indent=1)
print(out)
