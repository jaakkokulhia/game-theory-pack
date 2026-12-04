"""Check the description of all optimal strategies with raises: exact best-reply values against mixed step strategies."""
from fractions import Fraction as Fr
import random
from general import solution, all_plans, outcome

def lin_payoff(me, plan, z_lo, z_hi, opp):
    """Payoff of `plan` for `me` as a linear function a + b z valid for z in [z_lo, z_hi] (inside one opponent cell
    or between cells), against opp = [(lo, hi, {plan: w})]. Returns (a, b)."""
    a = Fr(0); b = Fr(0); zm = (z_lo + z_hi)/2
    for lo, hi, mix in opp:
        for q, w in mix.items():
            if w == 0: continue
            if me == 1: kind, amt = outcome(plan, q, S)
            else: kind, amt = outcome(q, plan, S)
            if kind == 'fix':
                a += w*(amt if me == 1 else -amt)*(hi - lo)
            else:
                # amt*[(min(hi,z)-lo)^+ - (hi-max(lo,z))^+], linear on [z_lo,z_hi] since no cut inside
                if zm <= lo: a += w*amt*(lo - hi)
                elif zm >= hi: a += w*amt*(hi - lo)
                else: a += w*amt*(-lo - hi); b += w*amt*2
    return a, b

def br_value(me, opp, plans, extra=None):
    """Integral over my hand of the best payoff (exact upper envelope), against the opponent's mixed step strategy.
    For P2 the first player's checks pay a showdown for 1, the same for all her plans: `extra` adds it."""
    pts = sorted({Fr(0), Fr(1)} | {x for lo, hi, _ in opp for x in (lo, hi)})
    tot = Fr(0)
    for z0, z1 in zip(pts, pts[1:]):
        lines = [lin_payoff(me, p, z0, z1, opp) for p in plans]
        if me == 1 and ('C',) in plans:
            i = plans.index(('C',)); lines[i] = (Fr(-1), Fr(2))          # check: 2z - 1
        if extra: lines = [(a + ea, b + eb) for (a, b), (ea, eb) in zip(lines, [extra(z0, z1)]*len(lines))]
        cuts = {z0, z1}
        for i in range(len(lines)):
            for j in range(i+1, len(lines)):
                (a1, b1), (a2, b2) = lines[i], lines[j]
                if b1 != b2:
                    z = (a2 - a1)/(b1 - b2)
                    if z0 < z < z1: cuts.add(z)
        cs = sorted(cuts)
        for u0, u1 in zip(cs, cs[1:]):
            m = (u0 + u1)/2
            a, b = max(lines, key=lambda l: l[0] + l[1]*m)
            tot += (u1 - u0)*(a + b*m)
    return tot

def p2_check_extra(rho):
    """P2's payoff from P1's checking hands (showdown for 1) as a linear function on a cell."""
    def f(z0, z1):
        a = Fr(0); b = Fr(0); zm = (z0 + z1)/2
        for lo, hi, mix in rho:
            w = mix.get(('C',), 0)
            if w == 0: continue
            if zm <= lo: a += w*(lo - hi)
            elif zm >= hi: a += w*(hi - lo)
            else: a += w*(-lo - hi); b += w*2
        return a, b
    return f
