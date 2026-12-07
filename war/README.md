# Equilibria of the Finite War of Attrition

By Jaakko Kulhia and Jari Kuikanmäki. This folder holds the programs that the appendices of the
paper print, with their stored output, and, in `lean/`, the Lean proofs of its results; Remark 6,
which explains an observation, in part heuristically, is the only numbered result not verified.

## Files

| File | What it is |
|---|---|
| `woa_complete.py` | the complete-information program (Appendix A): checks Sections 5 to 7 in exact arithmetic |
| `woa_complete_core.py`, `exact_lp.py`, `check_ne.py` | the shared functions and the exact simplex method (Appendix B): the payoff and the closed form of Theorem 3, a two-phase simplex method in fractions, and the test of each pair of supports for Theorem 10 |
| `crosscheck.py` | the cross-check in floating point by other methods (Appendix C) |
| `woa_private.py` | the private-value program (Appendix D): checks Section 8 |
| `complete.json`, `crosscheck.json`, `private.json` | the output of `woa_complete.py`, `crosscheck.py` and `woa_private.py` in the runs reported in the paper |
| `lean/` | the Lean project; see [`lean/README.md`](lean/README.md) |

## Running the programs

```bash
python3 woa_complete.py    # about 4 minutes, standard library only
python3 crosscheck.py      # a few seconds, needs NumPy
python3 woa_private.py     # about 30 seconds, needs NumPy
```

Each of the three checking programs writes its output to the `.json` file named above and stops
with an error if a check fails. `woa_private.py` takes two optional arguments, the largest `x` of
the dynamic programme (300) and of the list of all pure equilibria (6). `check_ne.py` is a module
of `woa_complete.py`; run on its own, `python3 check_ne.py X` checks Theorem 10 for `x ≤ X` and
writes `check_ne.json`.
