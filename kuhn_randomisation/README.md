# Kuhn Poker with n Cards: Optimal Play with Limited and Imperfect Randomisation

By Jaakko Kulhia and Jari Kuikanmäki. This folder holds the programs behind the paper's computations
and the finite checks of its proofs, with their stored results, and, in `lean/`, the Lean proofs of
its 13 numbered results. The paper builds on the paper of the folder [`kuhn`](../kuhn), which it
cites as K1.

## Files

| Folder | What it holds |
|---|---|
| `code/` | the programs (below) |
| `data/` | the stored results (JSON) and the logs of the runs; in `prop_exact_models/`, the integer programmes behind Proposition 11 in MPS format |
| `lean/` | the Lean project; see [`lean/README.md`](lean/README.md) |

## The programs

- `kuhn_beta.py`: the game with any bet; exact evaluation from the payoff formulas of Lemma 1 of K1
  and, independently, by walking the game tree deal by deal; the strategies `x_n` and `y_n` of K1;
  integer programmes for strategies with `k` outcomes.
- `kuhn.py`: the same for the bet 1, with the linear and integer programmes through HiGHS.
- `periods.py`: the periods `D_2` and `L` of K1 and the least numbers of outcomes `e_1` and `e_2`
  (Table 1).
- `check_beta.py`: Theorems 3(b) and 4(c) against integer programmes, the strategies of the proof
  of Theorem 6 evaluated exactly, and Table 1.
- `check_small_his.py`: the exact computation for `n = 4` and 6 used in Lemma 1 and Theorem 4.
- `check_ganzfried.py`: the strategies of Ganzfried (Appendix C) for the bet 1, evaluated exactly
  for every `n ≤ 1000` and compared with `x̂_n` and `y_n` (Proposition 2).
- `check_families.py`, `families.py`: the strategies `x(u)` of Lemma 10 and an exact check of the
  lemma.
- `coins_even.py`: Theorem 12(a), compared with the integer programmes of `biased.py`.
- `blocks.py`: the strategies `x̂_n` (Table 2 of K1) and `y_n` for the bet 1, and the value.
- `perfect.py`, `perfect3.py`: optimal play of the first player with `k` outcomes (integer
  programming over strategies that satisfy Lemma 1).
- `p2perfect.py`, `ladder.py`, `collect_small.py`: guarantees with `k` outcomes for both players.
- `prop_exact.py`: Proposition 11. Checks in exact arithmetic the certificates of its proof (the
  closed form and the enumeration for `n = 3`, the strategies of the second player for `n = 4` and
  8, the strategies of the first player and the multipliers for the crossing cards in part (c)),
  and solves the integer programmes of every case again, storing the strategies (exact fractions),
  the solver's status, dual bound, gap and node count, the value of the linear relaxation, and the
  models in MPS format.
- `seven_band.py`: `n = 7` with a coin of unknown bias; exact enumeration of the coin strategies
  whose actions are best replies to `y_7`, showing that no band wider than `[1/3, 2/3]` admits an
  optimal strategy.
- `biased.py`: a coin of known bias; `robust.py`, `robust_curves.py`, `robust_extra.py`,
  `band_record.py`, `exact_worst.py`: a coin of unknown bias.

Every value reported is computed in rational arithmetic. The solver is used only to search; each
strategy it returns is evaluated again exactly, and the evaluator from the formulas and the
game-tree evaluator agree on every strategy reported.

## Running the programs

Python 3 is needed, with NumPy, SciPy and `highspy` (the HiGHS solver); the runs reported in the
paper used Python 3.13, NumPy 2.5, SciPy 1.18 and HiGHS 1.16. Run the programs from `data/`, so that
their results are written there:

```bash
cd data
python3 ../code/check_small_his.py      # Lemma 1 and Theorem 4 for n = 4, 6 (seconds)
python3 ../code/check_ganzfried.py      # Proposition 2, n <= 1000 (seconds) -> check_ganzfried.json
python3 ../code/check_families.py       # Lemma 10, n <= 240 (minutes) -> check_families.json
python3 ../code/prop_exact.py --models  # Proposition 11 (2 minutes) -> prop_exact.json, models
python3 ../code/seven_band.py           # Section 6, n = 7 (a minute) -> seven_band.json
python3 ../code/coins_even.py           # Theorem 12(a): finite checks (a minute) -> coins_even.json
python3 ../code/check_beta.py P C       # Table 1 and Theorem 6 (about 4 minutes) -> check_beta.json
python3 ../code/check_beta.py A B       # Theorems 3(b) and 4(c), integer programmes (2 minutes)
```

`python3 ../code/prop_exact.py --no-ip` checks every certificate of Proposition 11 again in a few
seconds and keeps the stored solver records. The other stored results take from minutes to hours to
compute again:

| File in `data/` | Command (from `data/`) | Used for |
|---|---|---|
| `small_results.json` | `python3 ../code/collect_small.py` | Table 3, Proposition 11 |
| `ladder_p1_10_12.json` | `python3 ../code/ladder.py 10 12` | Figure 1, Section 4 |
| `perfect3_3_30.json` | `python3 ../code/perfect3.py 3 30 $(seq -s, 1 24)` | cross-check of Theorem 7 |
| `perfect3_31_56_from_log.json` | taken from `sweep_31_74.log`, the log of `perfect3.py 31 74 $(seq -s, 1 24)`, which stopped after `n = 56` | cross-check of Theorem 7 |
| `p2perfect_3_40_24.json`, `p2perfect_41_60_24.json` | `python3 ../code/p2perfect.py 3 40 24`, `... 41 60 24` | Table 3, cross-check of Theorem 9 |
| `biased_3_13_240.json` | `python3 ../code/biased.py 3 13 240` | Table 4, Figure 2, Theorem 12 (comparison) |
| `robust_curves_3_5_6_7_12.json` | `python3 ../code/robust_curves.py 3,5,6,7,12` | Figure 3 (fair-coin strategy) |
| `robust_extra.json` | `python3 ../code/robust_extra.py 3,5,6,7,12` | Table 5, Figure 3 (designed strategy) |
| `band_record.json` | `python3 ../code/band_record.py 15,25` | Section 6 (`n = 25`) |

`python3 ../code/exact_worst.py` computes again, exactly, the worst case over each band of biases of
the strategies stored in `robust_extra.json` and compares it with the stored values.
