# Limited and imperfect randomisation in Kuhn poker: the Lean formalisation

This folder is a Lean 4 project with the proofs of the results of the paper *Kuhn Poker with n
Cards: Optimal Play with Limited and Imperfect Randomisation*: all 13 of its numbered results. The
declarations are in `KuhnLean/LimRand/` (namespace `LimRand.<File>`). The paper builds on the paper
of the folder [`kuhn`](../../kuhn), which it cites as K1, and this project uses the formalisation of
K1: it holds the files of it that it needs, unchanged. The paper marks every verified result with
the name of its declaration and lists these results, with their declarations, before its
references.

## The game

The game, the strategies (`Kuhn.First`, `Kuhn.Second`) and the payoff (`Kuhn.payoff`) are those of
the formalisation of K1, with real probabilities. A strategy of the first player makes two
decisions with a card: whether to bet, with probability `s`, and, after a check and a bet, whether
to call, with probability `t`; so it bets with probability `s`, checks and calls with `(1 − s)t`
and checks and folds with `(1 − s)(1 − t)`. The second player decides with each card whether to
call a bet and whether to bet after a check.

- `LimRand.grid k` is the set `{0, 1/k, …, 1}`. A strategy has `k` outcomes if all its decisions
  are made with probabilities in it (`LimRand.Behav1`, `LimRand.Behav2`; for any set `S` of
  probabilities in place of the grid as well).
- `LimRand.V1k n β k` and `LimRand.V2k n β k` are `V₁(n;k)` and `V₂(n;k)`: the largest guarantee of
  the first player and the least concession of the second over strategies with `k` outcomes
  (`KNGaps.KuhnWorthBets.guarantee`, `concession`); both are attained
  (`LimRand.Integrality.V1k_isGreatest`, `V2k_isLeast`).
- `LimRand.coinSet p` is `{0, p, 1 − p, 1}`, the probabilities that one toss of a coin of bias `p`
  gives. A coin strategy (`LimRand.CoinFirst`, `LimRand.CoinSecond`) fixes for each card and each
  decision one of four rules: never, always, on heads, on tails; `play p` is the strategy it gives
  with a coin of bias `p`. `LimRand.Rob n ε` is `R(n;ε)`, the best guarantee of a coin strategy of
  the first player when the bias is only known to lie in `[1/2 − ε, 1/2 + ε]`.
- Optimality is that of the formalisation of K1: `Kuhn.OptX n β x` says that `x` wins at least
  `valueSum n β`, which is `n(n−1)` times the value, against every strategy of the second player,
  and `Kuhn.OptY` the same for the second player. No minimax theorem is used.

## The results

The statement of each result is a proposition in `KuhnLean/LimRand/Statements.lean` (Proposition 2
in `KuhnLean/LimRand/GanzfriedDefs.lean`), and `KuhnLean/LimRand/Main.lean` proves each one under
the name the paper gives; no result takes a hypothesis. All 13 numbered results are marked.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Lemma 1 | `lem:optimal` | `LimRand.Main.lem_optimal` | `β > 0` and `n ≥ n₀(β)`, and the bet 1 with `n ∈ {4, 6}`, as in the paper |
| Proposition 2 | `prop:ganzfried` | `LimRand.Main.prop_ganzfried` | the bet 1 and every `n ≥ 3`; the strategies are `LimRand.gzFirst` and `LimRand.gzSecond` |
| Theorem 3 | `thm:second` | `LimRand.Main.thm_second_a` | (b) is `LimRand.Main.thm_second_b`; `β > 0` and `n ≥ n₁(β)`, and the bet 1 with `n ≥ 3` |
| Theorem 4 | `thm:first` | `LimRand.Main.thm_first_a` | (b) is `thm_first_b` and (c) `thm_first_c`; the decks of Lemma 1, with `φ > 0` and `ψ > 0` |
| Lemma 5 | `lem:integrality` | `LimRand.Main.lem_integrality` | every `n` and every `β = β₁/β₂` with `β₁, β₂ > 0`, also when the fraction is not in lowest terms |
| Theorem 6 | `thm:worth` | `LimRand.Main.thm_worth_a` | (a) a rational bet `β > 0` and `n ≥ n₃(β)`; (b) is `thm_worth_b`; the values of `n₃` for the bets `1/2`, 1, 2, 3 and 4 are `n3_values` |
| Theorem 7 | `thm:p1` | `LimRand.Main.thm_p1` | the bet 1, `n ≥ 3` and `k ≥ 1`; both the form with `V₁(n;k)` and the form with an optimal strategy |
| Corollary 8 | `cor:p1` | `LimRand.Main.cor_p1` | the bet 1 and `n ≥ 3` |
| Theorem 9 | `thm:p2` | `LimRand.Main.thm_p2` | the bet 1, `n ≥ 3` and `k ≥ 1` |
| Lemma 10 | `lem:families` | `LimRand.Main.lem_families` | the family `x(u)` is `LimRand.xu` |
| Proposition 11 | `prop:exact` | `LimRand.Main.prop_exact_a` | (b) is `prop_exact_b` and (c) `prop_exact_c`; the bet 1; the lower bounds for every `k`, the equalities for the stated `k` |
| Theorem 12 | `thm:known` | `LimRand.Main.thm_known_a` | (b) is `thm_known_b` and (c) `thm_known_c`; the bet 1, biases in `[0, 1]` |
| Theorem 13 | `thm:immune` | `LimRand.Main.thm_immune_a` | (b) is `thm_immune_b` and (c) `thm_immune_c`; the bet 1; in (a), `R(n;1/4) = V(n)` for `n ≡ 15`, and for `n ≡ 7` with `n ≥ 25`, and `R(7;1/6) = V(7)` |

### Results for every bet: Lemmas 1 and 5, Theorems 3, 4 and 6

- `LimRand.Optimal.lem_optimal` (Lemma 1): for `n ≥ n₀(β)` this is K1's
  `KNGaps.KuhnAll.BAux.optX_iff`. For the bet 1 with 4 and 6 cards, `HisFacts` collects what K1's
  proof uses (the conclusions of K1's Lemma 14, the order `1 ≤ d₁ < d₀ < d₂ < n`, `y_n` card by
  card and its optimality); `his4` and `his6` establish them by exact computation, and
  `optX_iff_of_his` redoes K1's proof from them. `xn_optX'` gives that `x_n` is optimal on the same
  decks, and `masses'` that `0 < π < d₁ ≤ σ ≤ d₂ − 1` and `d₂ ≤ θ < n`.
- `LimRand.Second.thm_second_a`, `thm_second_b` (Theorem 3): from K1's Theorem 24(a) and
  Corollary 25 (`KNGaps.KuhnAllMain.thm_all_a`, `cor_all1`); the probabilities of `y_n` lie in
  `{0, 1, φ, ψ, χ}` (`yn_call_mem`, `yn_bet_mem`).
- `LimRand.First.thm_first_a`, `thm_first_b`, `thm_first_c` (Theorem 4): the construction of (b)
  sorts the middle summands with Mathlib's `Tuple.sort`; in (c) each probability of `x_n` is shown
  to be a multiple of `1/k` directly.
- `LimRand.Integrality.lem_integrality` (Lemma 5): the opponent has a pure best reply, and the
  probabilities of the deals are multiples of `1/k²` (of `1/k` for the second player).
  `V1k_eq_V_iff` and `V2k_eq_V_iff` show that `V₁(n;k) = V(n)` if and only if the first player has
  an optimal strategy with `k` outcomes, and likewise for the second player.
- `LimRand.Worth.thm_worth_a`, `thm_worth_b`, `n3_values` (Theorem 6 and the values of `n₃`):
  (a) from the certificate `LimRand.WorthA.cert_ak`, a strategy with `k` outcomes that wins at
  least `valueSum − C₁(β,k)` against every strategy of the second player. At the card where its
  folding and calling meet `w ≥ 0`, and where it bets above `d₂` `w ≤ 0`, whatever the lengths of
  the runs (`w_midT`, `w_topB`), so that only the run of folding cards that ends at `d₁` needs a
  length condition, `|W₁| ≤ 2(d₁ − b_L)`, which `n ≥ n₃(β)` gives (`Rx_xS_le`). (b) by rounding the
  probabilities of `y_n` to a nearest multiple of `1/k` (`LimRand.WorthB`), with the decks of 3 to
  6 cards for the bet 1 by K1's `Kuhn.theorem4`. `n3_values` needs `n₃(4) = 48`
  (`LimRand.Worth.n3_four`), which the formalisation of K1 does not give.

### The bet 1: Propositions 2 and 11, Theorems 7 and 9, Corollary 8, Lemma 10

- `LimRand.Ganzfried.prop_ganzfried` (Proposition 2): the second player's strategy is `y_n` card by
  card (`gzSecond_eq`); the first player's is `x̂_n` for even `n` (`gz_even_xhat`), and for odd
  `n ≥ 7` a strategy with probabilities that are multiples of `1/9` (`gz_odd_xs`) which forms a
  saddle point with `y_n`, one lemma for each odd residue of `n` mod 18; `n = 3, 5` by exact
  computation. Optimality is proved for rational probabilities and transferred to real ones
  (`optX_of_isOpt1`).
- `LimRand.Bet1.thm_p1`, `cor_p1` (Theorem 7 and Corollary 8): optimal strategies with `k`
  outcomes come from K1's pure optimal strategies (`Kuhn.theorem5`, made real by
  `Immune.coin_of_pure`), from the family `x(u)` with `u = ⌈k/3⌉/k`, which lies in `[1/3, 3/4]`
  for every `k ≥ 2`, from `x̂_n`, whose probabilities lie in `{0, 1/3, 2/3, 1}` (`xhat_behav`), and
  for even `n` from Theorem 4(c), where `σ = 3π + 1`. Necessity: for `k = 1` K1's `theorem5`, after
  `pure_real_to_rat` turns a real strategy without randomisation into a rational one; for
  `n ≡ 3, 5, 9, 17 (mod 18)` Lemma 5, as `N(n)` has denominator 3; for even `n` Theorem 4(c).
- `LimRand.Second.thm_p2` (Theorem 9): from Theorem 3(b), with `kμ` and `kν` whole if and only if
  `6/gcd(n − 1, 6)` divides `k`.
- `LimRand.Families.lem_families` (Lemma 10): `condB_xfam_iff` reduces the conditions of Lemma 1
  for the strategies of the family to `w(d₂) ≥ 0 ≥ w(d₂ + 1)`.
- `LimRand.ExactA.prop_exact_a` (Proposition 11(a)), for every `k` at once: `guar_le3` bounds the
  guarantee of a strategy with `k` outcomes by its winnings against four fixed replies of the
  second player; `three_k2_payoff` writes `3k²` times these winnings as the paper's identity plus
  two terms that do not lower it, which is the paper's step "card 1 folds and card 3 calls after a
  check and a bet", and `core` and `four` are the paper's case analysis mod 3, over the integers.
  `attained` gives the paper's strategies that reach the bound.
- `LimRand.ExactB.prop_exact_b` (Proposition 11(b)): the five strategies of the second player in
  the paper's proof bound the first player's guarantee (`guar_le_cert`, the values checked by
  `decide +kernel`), which gives the lower bounds `lower4` and `lower8` for every `k`; the
  equalities come from 40 strategies with `k` outcomes found by the paper's integer programmes and
  evaluated exactly (`upper`); `4 ∣ k` from Theorem 7.
- `LimRand.ExactC.prop_exact_c` (Proposition 11(c)): `lower_odd` is the paper's crossing-card
  argument, with the authors' 24 strategies of the first player and multipliers, whose least
  values over all strategies of the second player are checked by `decide +kernel`; the equalities
  come from 48 stored strategies with `k` outcomes; even `k` from Theorem 9; `k = 1` from K1's
  Theorem 12 (`KNGaps.KuhnWorth2.thm_worth2`), whose value for the four decks is checked exactly
  (the paper cites K1's Corollary 13, which is that value), with one pure strategy for each deck.

### A coin of known or unknown bias: Theorems 12 and 13

- `LimRand.Known.thm_known_a`, `thm_known_b` (Theorem 12(a) and (b)): the condition of (a) is
  Theorem 4(b) with the totals of `eq:pieven`; `sumOf_coin_iff` writes a sum of `N` coin
  probabilities as `a + ip + j(1 − p)` with `a + i + j ≤ N`, so that for a rational bias the
  condition is a finite count, decided by `decide` (`Fits`): this settles the bias `5/12` for the
  seven exceptions and for a first deck in each even class mod 18, from which the shift by 18
  gives the rest, and the decks 6, 10 and 12, where at most two summands make `π` and leave
  finitely many candidate biases. (b) from K1's pure optimal strategies, `x̂_n` and the family
  `x(u)`.
- `LimRand.Second.thm_known_c` (Theorem 12(c)) and `thm_immune_b` (Theorem 13(b)): from
  Theorem 3(a) and the probabilities of `y_n`.
- `LimRand.Immune.thm_immune_a` (Theorem 13(a)): if a coin strategy is optimal at infinitely many
  biases, one of finitely many pure replies holds it to `N(n)` at infinitely many of them; the
  payoff against that reply is a polynomial in the bias of degree at most 2, hence constant, and
  its value at the bias 0 is a whole number (`N1_int_of_infinite`). Conversely, K1's pure optimal
  strategies (`coin_of_pure`) and the family `x(u)` give coin strategies optimal on an interval,
  and `rob_eq_V` turns a coin strategy that is optimal at every bias in `[1/2 − ε, 1/2 + ε]` into
  `R(n;ε) = V(n)`. It is applied to `LimRand.xuCoin n`, which plays `x(p)` at the bias `p`: on
  `[1/4, 3/4]` for `R(n;1/4)`, and on `[1/3, 2/3]`, inside `[1/3, 3/4]`, for `R(7;1/6)`.
  `window15` is the inequality `eq:window`.
- `LimRand.Immune.thm_immune_c` (Theorem 13(c)): from Theorem 4(a); `Main.thm_immune_c` applies it
  to `First.thm_first_a`.

## Differences from the paper

- Theorem 13(a): the statement that no coin strategy is optimal on `[1/2 − ε, 1/2 + ε]` with
  `ε > 1/4` is proved for every such `ε`, also when the interval reaches outside `[0, 1]`.
- `R(n;ε)` is an infimum over the biases, which needs the guarantees to be bounded below;
  `LimRand.Immune.guarantee_ge` gives the bound `−2n²/(n(n−1))` for the bet 1, which the paper
  does not need to state.
- Lemma 5 is proved for every `n` and for `β₁/β₂` not necessarily in lowest terms.
- Proposition 2: Ganzfried's strategies are defined from the paper's description, which gives
  every probability; the definitions agree card by card with the paper's program
  `check_ganzfried.py` for `n = 3, …, 60`. For odd `n` the first player's call after a check and a
  bet, which the paper describes in words, is written as a cut-off ratio, as the program computes
  it.
- Theorem 12(a): the paper's claim about the bias `5/12` rests on a program; the formal proof
  decides it exactly.

## What to read

- `KuhnLean/LimRand/Defs.lean`: `grid`, `Behav1`, `Behav2`, `SumOf`, `V1k`, `V2k`, `coinSet`, the
  coin strategies and `Rob`, and the family `xu`.
- `KuhnLean/LimRand/Statements.lean`: the statements of all the results but Proposition 2.
- `KuhnLean/LimRand/GanzfriedDefs.lean`: Ganzfried's strategies and the statement of
  Proposition 2.
- `KuhnLean/LimRand/Main.lean`: one declaration per result.
- `KuhnLean/LimRand/ExactB.lean` and `ExactC.lean`: the certificates and strategies of
  Proposition 11 from the authors' data, written out as exact fractions.
- From the formalisation of K1: `KuhnLean/Kuhn/Defs.lean` (the game, `x_n`, `y_n`, `valueSum`),
  `OptX` and `OptY` in `KuhnLean/Kuhn/Second.lean`, `KuhnLean/KNGaps/KuhnAllDefs.lean` (`CondB`,
  `bL`, `bH`) and the definitions of `guarantee`, `concession` and `V` in
  `KuhnLean/KNGaps/KuhnWorthBets.lean`.

## Checking the proofs

The proofs are checked with Lean `v4.37.0-rc1` and Mathlib at commit `31ce06ea`, fixed by
`lean-toolchain` and `lake-manifest.json`. Install Lean with
[elan](https://github.com/leanprover/elan), then, in this folder:

```bash
lake exe cache get        # download the compiled Mathlib
lake build                # checks every proof
lake env lean Verify.lean # prints the statements and the axioms used
```

`Verify.lean` prints the statements of the 24 declarations of `KuhnLean/LimRand/Main.lean`, one for
each result or part of a result, in the order of the paper, and the axioms that these and 35
further declarations of `KuhnLean/LimRand/` depend on. Every line of axioms reads `[propext,
Classical.choice, Quot.sound]`, the standard axioms of Lean and Mathlib, with no exception. No line
shows `sorryAx`, and no proof uses `native_decide`.

The library keeps the name `KuhnLean` of the formalisation from which these files are taken. It
holds the 19 files of `KuhnLean/LimRand/` and the 34 files of the project in
[`../../kuhn/lean`](../../kuhn/lean) that they import, unchanged: 12 of `KuhnLean/Kuhn/` and 22 of
`KuhnLean/KNGaps/`. Its `lakefile.toml` sets `allowNonModules = true`: without it, Lake copies a
warning about files without a `module` header into the build record of each file once for every
import path, and with the imports of this project the records grow without bound.
