"""Small exact computations stored for the paper: gap laws and the table of values."""
import os, sys, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from kuhn import p1_V_k, p1_mixed_value
from blocks import Vstar
from p2perfect import p2_Vk

out = {}
# P1 gap law for n = 3 (k <= 30), n = 4 (k <= 24), n = 8 (k <= 16)
for n, K in ((3, 30), (4, 24), (8, 16)):
    rows = []
    for k in range(1, K + 1):
        v, s, r = p1_V_k(n, k)
        rows.append([k, str(v), str((Vstar(n) - v) * n * (n - 1))])
    out[f'p1_gap_n{n}'] = rows
# P2 gap law for n = 4, 10, 16, 22 (k <= 25)
for n in (4, 10, 16, 22):
    rows = []
    for k in range(1, 26):
        v, y, st = p2_Vk(n, k)
        rows.append([k, str(v), str((v - Vstar(n)) * n * (n - 1))])
    out[f'p2_gap_n{n}'] = rows
# values for n = 3..13: V*, V1, V2, V3, V4, V6, V12 (first player) and second player's V(k)
tab = []
for n in range(3, 14):
    row = dict(n=n, Vstar=str(Vstar(n)))
    for k in (1, 2, 3, 4, 6, 12):
        row[f'V{k}'] = str(p1_V_k(n, k)[0])
        row[f'W{k}'] = str(p2_Vk(n, k)[0])
    tab.append(row)
out['values'] = tab
json.dump(out, open('small_results.json', 'w'), indent=1)
print("stored", list(out))
