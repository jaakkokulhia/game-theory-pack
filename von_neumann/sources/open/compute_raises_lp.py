"""Linear programmes on n hands (ties pay nothing) for the limit game with B = 2: data/raises_lp.json."""
import json
from raises import solve
out = {}
for k in (1, 2, 3):
    v, _, _ = solve(120, k, 2.0, 1)
    out[str(k)] = v
json.dump(dict(n=120, B=2, values=out), open('data/raises_lp.json', 'w'), indent=1)
print(out)
