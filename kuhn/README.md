# Kuhn Poker with n Cards and Any Bet Size: The Value and Optimal Play Without Randomisation

By Jaakko Kulhia and Jari Kuikanmäki. This folder holds the programs that the paper's proofs and
computations use, with their stored output, and, in `lean/`, the Lean proofs of its 27 theorems,
lemmas and corollaries; Conjectures 28 and 29 are open.

## Files

| File | What it is |
|---|---|
| `kuhn_any_bet.py` | the optimal strategies of Theorem 2, the value, and the criteria of Theorems 4 and 5 for every bet (Appendix A) |
| `kuhn_verify.py`, `kuhn_worth.py`, `kuhn_second.py` | the computer-assisted steps of the proofs of Theorems 6 to 8, 10 and 12, for the bet 1 (Appendix A) |
| `kuhn_optimal.py` | checks of Lemma 26, Theorem 24(a) and Corollary 25, exact (Appendix A) |
| `kuhn_faces.py` | the dimensions of the polytopes of Theorem 24, by linear programmes (SciPy, floating point) |
| `kuhn_worth_bets.py` | checks of the strategies in the proof of Theorem 27 (exact), and V1, V2 by dynamic programming (NumPy, whole numbers) for Table 5 and Conjectures 28 and 29 |
| `kuhn_optimal.json`, `kuhn_faces.json`, `kuhn_worth_bets.json` | the stored output of `kuhn_optimal.py`, `kuhn_faces.py` and `kuhn_worth_bets.py` |
| `lean/` | the Lean project; see [`lean/README.md`](lean/README.md) |

## Running the programs

```bash
python3 kuhn_optimal.py       # under a minute, standard library only
python3 kuhn_worth_bets.py    # about 5 minutes, needs NumPy
python3 kuhn_faces.py         # several minutes, needs NumPy and SciPy
```

Each program stops with an error if a check fails. `kuhn_any_bet.py`, `kuhn_verify.py`,
`kuhn_worth.py` and `kuhn_second.py` run as Appendix A describes; `kuhn_worth.py` and
`kuhn_second.py` use `kuhn_verify.py`. Python 3 is needed, with the standard library only where no
other package is named.
