# Solutions to Twenty-Eight Problems on von Neumann Poker

By Jaakko Kulhia and Jari Kuikanmäki. This folder holds the programs that compute or check the
numbers of the paper and the computer-assisted steps of its proofs, and, in `lean/`, the Lean
proofs of every theorem, lemma, proposition and corollary of the paper.

## Files

| File | What it is |
|---|---|
| `sources/finite`, `sources/dist`, `sources/dep`, `sources/newman` | the programs printed in Appendices A to N |
| `sources/open` | the programs of Chapters 13, 14 and 16 to 21 and Section 22.5, with their stored output in `data/` |
| `lean/` | the Lean project; see [`lean/README.md`](lean/README.md) |

## The parts and their sources

The paper merges five earlier papers. Their programs are kept in the folders of `sources/` named
below; the comments of the programs cite results by the numbers of the original papers, and the
tables at the end of this file give the numbers in this paper.

| part | chapters | programs and original paper |
|---|---|---|
| — | 1 Introduction, 2 The problems answered | new |
| I The deck of n cards | 3 to 5 | `sources/finite`: *Finite von Neumann Poker: The Value for Every Deck Size and Optimal Play Without Randomisation* |
| II Hand distributions, suits and dependent hands | 6 to 8 | `sources/dist`: *Von Neumann Poker with Arbitrary Hand Distributions, Suits, Several Bets and a Raise* |
| | 9 | `sources/dep`: *Von Neumann Poker with Dependent Hands* |
| III Several bets and raises | 10, 15 | `sources/dist` |
| | 11, 12 | `sources/newman`: *Newman's Poker with Finitely Many Cards, and a Three-Player Model* |
| | 13, 14 | `sources/open`: *Open Questions on von Neumann's Poker* |
| IV The questions of von Neumann and Morgenstern | 16 to 21 | `sources/open`; Section 21.1 from `sources/newman` |
| V Computations and what remains open | 22, 23 | all five |

## Programs

### `sources/finite` (Part I; Appendices A to C)

Python 3, standard library only, exact arithmetic.

- `vn_solve.py` — `python3 vn_solve.py B NMAX`: the value, the deck sizes at which each player can
  play optimally without randomising, and what randomisation is worth to each player, for the bet
  B and n ≤ NMAX.
- `vn_closed.py` — `python3 vn_closed.py`: checks the closed formulas (uses `vn_solve.py`); writes
  `vn_closed.json`.
- `gvn_pure.py` — `python3 gvn_pure.py`: checks the first player's best strategy without
  randomisation for every real bet; writes `data/pure.json`.

### `sources/dist` (Chapters 7, 8, 10 and 15; Appendices D to H)

Python 3; `gvn_lp.py` and `gvn_raise.py` also use NumPy and SciPy. Each program writes its results
to `data/` in this folder.

- `gvn_laws.py` — arbitrary distributions; `gvn_decks.py` — decks with repeated ranks and suits;
  `gvn_bets.py` — several bet sizes; `gvn_lp.py` — linear programmes compared with the exact
  formulas; `gvn_raise.py` — the game with a raise.

### `sources/dep` (Chapter 9; Appendices I and J)

- `gvn_dep.py` — dependent hands (NumPy, SciPy); `gvn_lp.py` — the linear programme that it uses.
  This `gvn_lp.py` is not the file of the same name in `sources/dist`.

### `sources/newman` (Chapters 11 and 12 and Section 21.1; Appendices K to N; Section 22.4)

Python 3; `newman_check.py` and `newman_period.py` use the standard library only, with exact
arithmetic; `newman_lp.py` uses NumPy and SciPy, and `three_check.py` NumPy.

- `newman_check.py` — Theorems 46, 47 and 49, including the computation that the proof of
  Theorem 49(a) needs for n ≤ 101, and Tables 12 and 13.
- `newman_lp.py` — linear and integer programmes compared with Theorem 45 and Theorem 49.
- `newman_period.py` — Theorem 48: the period L_b and the correction over two periods for
  b = 2, 3 and 4.
- `three_check.py` — the continuous three-player model of Theorem 77 and Table 20, and the
  searches for equilibria in pure strategies with n cards described in Section 22.4.

### `sources/open` (Chapters 13, 14 and 16 to 21; Section 22.5)

Python 3 with NumPy and SciPy (HiGHS through `scipy.optimize.linprog`). Run the programs in this
folder. Each writes its results to `data/`, which holds the output of the runs reported in the
paper.

| program | what it does | paper | time |
|---|---|---|---|
| `compute_avg.py` | the averaged strategy: best replies hand by hand in exact arithmetic for 11 pairs (a, b), every S ≤ 160 and every cut, against the closed form; the best cut; zeros; the irrational ratio 1 + √5 | Theorem 64, Corollary 65, Table 15 | ~1 min |
| `compute_sec9.py` | good strategies that bid low and then see: exact test of the criterion of Theorem 66; linear programmes for the largest probability of seeing; closed forms of Corollary 67; the scan behind Proposition 68 | Theorem 66, Corollary 67, Proposition 68, Table 16 | ~2 min |
| `compute_raises.py` | any number of raises: exact verification of the equilibrium of Theorem 58 for 63 sequences of stakes; limit and pot-limit values | Theorem 58, Corollaries 59 and 60 | ~1 min |
| `compute_raises_lp.py` | linear programmes on 120 hands for limit betting with B = 2 | Section 22.5 | ~1 min |
| `compute_allequil.py` | all optimal strategies with raises: strategies built from the conditions of Theorem 61 and violations of each condition, tested in exact arithmetic against the best reply | Theorem 61 | seconds |
| `compute_transfer.py` | discrete hands: the thresholds of Part II of the supplement solved exactly and the discretised strategies checked; widths and oscillations by linear programmes; the game with two bet sizes and one raise | Corollary 70, Table 17, Proposition 72, Corollary 73 | ~3 min |
| `compute_44.py` | formulas (3.7.4), (4.2.4) and (3.8.1) of Part II of the supplement against our own solution for 40 random systems of bids | Proposition 71 | seconds |
| `compute_finite.py` | decks dealt without replacement: every card and every plan, integer arithmetic | Theorem 74, Table 18 | ~10 min |
| `compute_finite_any.py` | finitely many hands with raises, every number of hands, with and without replacement: all solutions of the conditions of Theorem 75 checked against the definition of the game; the conditions compared with that check on about 146,000 cut points; agreement with Theorem 62 for one raise; the residue classes | Theorem 75, Corollary 76, Table 19 | ~1.5 min |
| `compute_three.py` | three players: the conditions of Theorem 78 against direct summation over all deals and card-by-card counting; all equilibria of threshold form for n ≤ 2000; the construction of Corollary 79(b) | Theorem 78, Corollary 79, Table 21 | ~1 min |

Modules: `avg_core.py` (the averaged strategy), `part1.py` (simultaneous bids with S hands),
`general.py` (Theorem 58 and its exact verifier), `raises.py` (linear programmes with raises),
`finite_check.py` (decks without replacement), `simbids.py` and `part2.py` (several bids),
`ratfun.py` and `ratfun_lin.py` (exact linear algebra), `multi.py`, `multi_exact.py`,
`boundary_solve.py` and `finite_multi.py` (several bet sizes with raises), `allequil.py`
(Theorem 61), `finite_raises.py` (Theorem 75 and Corollary 76), `three_player.py` (Theorem 78).
Supporting scripts: `check_family.py` tests Proposition 57 on random step functions;
`item4_danger.py` lists the cards treated separately in the proof of Theorem 74.

## Numbers in the comments of the programs

The comments of the programs refer to results by the numbers of the original papers. The tables
below give the corresponding numbers in this paper (the numbers of Part I are those of its original
paper). In [`lean/README.md`](lean/README.md) the parts on the original papers of `sources/dist`,
`sources/dep` and `sources/newman` use these original numbers as well.

*Von Neumann Poker with Arbitrary Hand Distributions, Suits, Several Bets and a Raise*
(`sources/dist`)

| original | this paper |
|---|---|
| Lemma 1 | Lemma 28 |
| Theorem 2 | Theorem 29 |
| Corollary 3 | Corollary 30 |
| Table 1 | Table 6 |
| Theorem 4 | Theorem 33 |
| Theorem 5 | Theorem 34 |
| Corollary 6 | Corollary 35 |
| Table 2 | Table 7 |
| Theorem 7 | Theorem 44 |
| Table 3 | Table 8 |
| Table 4 | Table 11 |
| Theorem 8 | Theorem 62 |
| Corollary 9 | Corollary 63 |
| Table 5 | Table 14 |
| Lemma 10 | Lemma 31 |
| Lemma 11 | Lemma 32 |
| Lemma 12 | Lemma 36 |

*Von Neumann Poker with Dependent Hands* (`sources/dep`)

| original | this paper |
|---|---|
| Lemma 1 | Lemma 37 |
| Proposition 2 | Proposition 38 |
| Theorem 3 | Theorem 39 |
| Theorem 4 | Theorem 40 |
| Table 1 | Table 9 |
| Theorem 5 | Theorem 41 |
| Table 2 | Table 10 |
| Lemma 6 | Lemma 42 |
| Lemma 7 | Lemma 43 |
| Table 3 | Table 22 |

*Newman's Poker with Finitely Many Cards, and a Three-Player Model* (`sources/newman`)

| original | this paper |
|---|---|
| Theorem 1 | Theorem 45 |
| Theorem 2 | Theorem 46 |
| Theorem 3 | Theorem 47 |
| Theorem 4 | Theorem 48 |
| Theorem 5 | Theorem 49 |
| Table 1 | Table 12 |
| Table 2 | Table 13 |
| Lemma 6 | Lemma 50 |
| Lemma 7 | Lemma 51 |
| Lemma 8 | Lemma 52 |
| Lemma 9 | Lemma 53 |
| Lemma 10 | Lemma 54 |
| Lemma 11 | Lemma 55 |
| Lemma 12 | Lemma 56 |
| Theorem 13 | Theorem 77 |
| Table 3 | Table 20 |

*Open Questions on von Neumann's Poker* (`sources/open`)

| original | this paper |
|---|---|
| Theorem 1 | Theorem 64 |
| Corollary 2 | Corollary 65 |
| Table 1 | Table 15 |
| Theorem 3 | Theorem 66 |
| Corollary 4 | Corollary 67 |
| Proposition 5 | Proposition 68 |
| Table 2 | Table 16 |
| Proposition 6 | Proposition 57 |
| Theorem 7 | Theorem 58 |
| Corollary 8 | Corollary 59 |
| Corollary 9 | Corollary 60 |
| Theorem 10 | Theorem 61 |
| Theorem 11 | Theorem 69 |
| Corollary 12 | Corollary 70 |
| Proposition 13 | Proposition 71 |
| Table 3 | Table 17 |
| Proposition 14 | Proposition 72 |
| Corollary 15 | Corollary 73 |
| Theorem 16 | Theorem 74 |
| Table 4 | Table 18 |
| Theorem 17 | Theorem 75 |
| Corollary 18 | Corollary 76 |
| Table 5 | Table 19 |
| Theorem 19 | Theorem 78 |
| Corollary 20 | Corollary 79 |
| Table 6 | Table 21 |
