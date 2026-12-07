# Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous Benchmarks

By Jaakko Kulhia and Jari Kuikanmäki. This folder holds the six programs of the paper with their
stored output and, in `lean/`, the Lean proofs of its results; Remark 18, which explains a result
heuristically, is the only numbered result not verified.

| Part | Content |
|---|---|
| I | First-price auction, three bidders: a symmetric pure equilibrium exists if and only if 3 does not divide x or x is 0 or 3; it is floor(2v/3) (Theorem 2) |
| II | All-pay auction, two bidders: a pure equilibrium exists if and only if x ≤ 5 or x = 8, under both tie rules (Theorems 9 and 10) |
| III | All-pay auction, two bidders, ties lost: the symmetric mixed equilibrium written out (Theorem 16; its existence and uniqueness are due to Rasooly, 2023) and compared with the continuous equilibrium v²/(2x): the highest bid is x/2 + (1/4) ln x + O(1) and the expected payment x/6 + (1/4) ln x + O(1) (Theorem 17) |
| IV, V | Computations and open problems |

Values and bids lie in {0, …, x}, values are independent and uniform, and S = x + 1.

## Files

| File | What it is |
|---|---|
| `fpa3.py`, `explore.py` | Part I: the verification program (Appendix A) and the search for asymmetric equilibria (Appendix B) |
| `allpay2.py`, `crosscheck.py` | Part II: the verification program (Appendix C) and the second count of the equilibria (Appendix D) |
| `symeq.py`, `supports.py` | Part III: the verification program (Appendix E) and the independent search over supports by linear programming (Appendix F) |
| `*.json` | the output of the runs reported in the paper |
| `lean/` | the Lean project; see [`lean/README.md`](lean/README.md) |

## Running the programs

```bash
python3 fpa3.py         # about 10 seconds
python3 explore.py      # about 1 minute; needs NumPy
python3 allpay2.py      # about 25 seconds
python3 crosscheck.py   # about 2 seconds; needs NumPy
python3 symeq.py        # about 3 minutes
python3 supports.py     # about 15 minutes; needs NumPy and SciPy
```

`XLOST=4 XFAIR=4 python3 supports.py` runs a smaller search in about 30 seconds. The six programs
write their output to the `.json` file of the same name; the verification programs stop with an
error if a check fails.
