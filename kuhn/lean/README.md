# Kuhn poker with n cards and any bet size: the Lean formalisation

This folder is a Lean 4 project with the proofs of the results of the paper *Kuhn Poker with n Cards
and Any Bet Size: The Value and Optimal Play Without Randomisation*: its 27 theorems, lemmas and
corollaries (Conjectures 28 and 29 are open). The declarations are in `KuhnLean/Kuhn/` (namespace
`Kuhn`) and in the files `Kuhn*.lean` of `KuhnLean/KNGaps/` (namespace `KNGaps.<File>`). The paper
marks every verified result with the name of its declaration and lists these results, with their
declarations, before its references. The numbers in this file are those of the paper, which numbers
its results in one sequence.

## The game

Each player antes one chip and receives one of the cards `1, …, n`; all `n(n−1)` ordered deals
count. The first player checks or bets `β`. After a bet the second player folds or calls (the higher
card wins `1 + β`). After a check the second player checks (the higher card wins 1) or bets `β`, and
the first player then folds or calls. A strategy of the first player (`First`) gives, for each card,
the probabilities of betting, of checking and calling, and of checking and folding; one of the
second player (`Second`) gives the probabilities of calling a bet and of betting after a check.
`payoff n β x y` is the first player's winnings summed over the deals. The bet lies in any ordered
field with a floor function.

## The results

Every theorem, lemma and corollary of the paper, 27 results in all, is marked with a declaration;
the one remark is not numbered, and Conjectures 28 and 29 are open. Lemma 1, Theorems 2 and 4,
Theorem 5(a) and Lemmas 14 to 17 are verified for a bet in any ordered field with a floor function,
the real numbers among them. Among Results 1 to 23, those for a rational bet and for the bet 1 are
stated for strategies with rational probabilities; for values, guarantees and the optimality of
strategies this loses nothing, since the payoff is linear in the strategy of each player and the
pure strategies are among them. A value is stated as a certificate: strategies of the two players
such that the first gains at least the value against every strategy of the second and the second
concedes at most the value against every strategy of the first.

Theorems 24 and 27, Corollary 25 and Lemma 26 are stated for strategies with real probabilities,
and part (a) of Theorem 27 for a rational bet. In Theorem 24 and Corollary 25 a strategy is optimal
if it guarantees the value against every strategy of the other player (`Kuhn.OptX`, `Kuhn.OptY`),
the optimal strategies are taken as vectors of probabilities (`KNGaps.KuhnAll.Opt1`,
`KNGaps.KuhnAll.Opt2`), a polytope is the convex hull of a finite set
(`KNGaps.KuhnAll1.IsPolytope`), and its dimension is that of the affine space that it spans (the
`Module.finrank` of its `vectorSpan`).

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Lemma 1 | `lem:payoffs` | `Kuhn.payoff_eq_W` | (b) is `Kuhn.payoff_eq_zw`; a bet in any ordered field |
| Theorem 2 | `thm:value` | `Kuhn.theorem1` | a bet in any ordered field with floor; a saddle point of `x_n` and `y_n` with the payoff `valueSum` |
| Corollary 3 | `cor:value` | `KNGaps.KuhnWorth2Value.cor_value` | a rational bet; the period of `κ_β` is `KNGaps.KuhnWorth2Value.kappaB_periodic` |
| Theorem 4 | `thm:second` | `Kuhn.theorem2` | then `y_n` is optimal: `Kuhn.theorem2_yn`; a rational bet: `Kuhn.theorem2_rat`; an irrational bet: `Kuhn.nu_not_int` |
| Theorem 5 | `thm:first` | `Kuhn.theorem3a` | the conditions on `w`: `Kuhn.wcond_iff`; (b) `Kuhn.theorem3b` and (c) `Kuhn.theorem3c`, for a rational bet |
| Theorem 6 | `thm:value1` | `KNGaps.KuhnXhatThm.xhat_optimal` | rational probabilities; the value and `y_n` with probabilities in any ordered field with floor: `Kuhn.theorem4`; `n ≤ 6` by exact computation |
| Theorem 7 | `thm:first1` | `Kuhn.theorem5` | the strategies: `KNGaps.KuhnXhatThm.xhat_blocks`, `KNGaps.KuhnXhatThm.xhat_pure` |
| Theorem 8 | `thm:second1` | `Kuhn.theorem6` | the strategy: `Kuhn.theorem6_yn` |
| Corollary 9 | `cor:pure` | `Kuhn.corollary2` | |
| Theorem 10 | `thm:worth` | `KNGaps.KuhnWorth1Thm.thm_worth` | `V₁` as a certificate over pure strategies |
| Corollary 11 | `cor:worth` | `KNGaps.KuhnWorth1Thm.cor_worth` | |
| Theorem 12 | `thm:worth2` | `KNGaps.KuhnWorth2.thm_worth2` | `n = 8`: `KNGaps.KuhnWorth2.thm_worth2_eight`; `n ≤ 30` by evaluation in the kernel, larger `n` by algebra |
| Corollary 13 | `cor:worth2` | `KNGaps.KuhnWorth2.cor_worth2` | |
| Lemma 14 | `lem:his` | `KNGaps.KuhnLemHis.lemma_his` | the paper's hypotheses `β > 0`, `μ ≥ 1`; a bet in any ordered field with floor |
| Lemma 15 | `lem:masses` | `KNGaps.KuhnLemMasses.lemma_masses` | the identities for every `n`, the consequences for `n ≥ n₀(β)`; `d₀ < θ` strictly |
| Lemma 16 | `lem:her` | `KNGaps.KuhnLemHer.lemma_her` | also without `μ ≥ 1` and with `π ≥ 0`: `KNGaps.KuhnLemHer.her_general` |
| Lemma 17 | `lem:calls` | `Kuhn.calls_total` | for strategies that are best replies to each other, as optimal strategies are (`Kuhn.support_of_value`); a bet in any ordered field |
| Lemma 18 | `lem:integer` | `KNGaps.KuhnLemInteger.lemma_integer` | the bet 1, rational probabilities |
| Lemma 19 | `lem:near` | `KNGaps.KuhnWorth1Upper.lemma_near` | every strategy `x`, not only pure ones; `y` optimal with rational probabilities |
| Lemma 20 | `lem:threshold` | `KNGaps.KuhnBet2LemBlocks.lemma_threshold` | every rational bet `β ≥ 0`, where the paper has the bet 1 |
| Lemma 21 | `lem:twoblocks` | `KNGaps.KuhnBet2LemBlocks.lemma_twoblocks` | the bet 1 |
| Lemma 22 | `lem:reduced` | `KNGaps.KuhnBet2LemReduced.lemma_reduced` | hypothesis `C ≤ n`, implicit in the paper |
| Lemma 23 | `lem:bound` | `KNGaps.KuhnBet2LemBound.lemma_bound` | the paper's hypotheses `n ≥ 32` and `μ₀ ≥ 11`; `n ≥ 32` is redundant |
| Theorem 24 | `thm:all` | `KNGaps.KuhnAllMain.thm_all_a` | `β > 0` and `n ≥ n₁(β)`, strategies with real probabilities; (b) is `KNGaps.KuhnAllMain.thm_all_b` |
| Corollary 25 | `cor:all1` | `KNGaps.KuhnAllMain.cor_all1` | the bet 1 and `n ≥ 3`, the dimensions for `n ≥ 21`; without the program's checks for `4 ≤ n ≤ 20` |
| Lemma 26 | `lem:mixed` | `KNGaps.KuhnAllMain.lem_mixed` | `β > 0` and `n ≥ n₁(β)`; best replies against every strategy with real probabilities |
| Theorem 27 | `thm:worthbets` | `KNGaps.KuhnWorthBets.thm_worthbets_a` | (a) a rational bet `β > 0` and `n ≥ n₃(β)`; (b) is `KNGaps.KuhnWorthBets.thm_worthbets_b`, for every real bet `β > 0` and `n ≥ n₀(β)` |

### The value for every bet: Lemmas 1 and 14 to 16, Theorem 2 and Corollary 3

- `payoff_eq_W`, `payoff_eq_zw` (Lemma 1): the payoff as a sum over the first player's cards of
  `B W_B + K W_K + F W_F`, and as `payoff x 0` plus a sum over the second player's cards of
  `γ z + η w`.
- `saddle`: two strategies that use only best actions card by card against each other form a
  saddle point of the payoff.
- `KNGaps.KuhnLemHis.lemma_his` (Lemma 14): `d₁ < d₀ < d₂` and the comparisons (a)–(d) against
  `y_n`, under the paper's hypotheses; the cards `d₀`, `d₁`, `d₂` are natural numbers `dc0`, `dc1`,
  `dc2`, equal to them by `KNGaps.KuhnLemHis.dc_cast`. It supersedes `his`, the form under the
  hypotheses `Hyp` on the numbers that define `x_n` and `y_n`, which the proof of Theorem 2 uses.
- `KNGaps.KuhnLemMasses.lemma_masses` (Lemma 15): the five identities for every `n` and, with
  `KNGaps.KuhnLemMasses.conseq`, the consequences for `n ≥ n₀(β)`, with `π > 0` and `π < d₁`
  strict; `d₀ ≤ θ` holds strictly (`KNGaps.KuhnLemMasses.d0_lt_tht`). `hyp_of_le` gives the
  hypotheses `Hyp` for `n ≥ n₀(β) = max(4 + β + 2/β, 3 + 3β/2 + β²/4)`.
- `KNGaps.KuhnLemHer.lemma_her` (Lemma 16): the comparisons against `x_n` under the paper's
  hypotheses; `KNGaps.KuhnLemHer.her_general` holds without `μ ≥ 1` (`n ≥ 2` suffices) and with
  `π ≥ 0` in place of `π > 0`. `her` is the form under `Hyp`.
- `theorem1` (Theorem 2, `β > 0` in any ordered field with a floor function, `n ≥ n₀(β)`): `x_n`
  and `y_n` are strategies, `payoff x y_n ≤ payoff x_n y_n ≤ payoff x_n y` for all strategies `x`
  and `y`, and `payoff x_n y_n = −β(n−1)(βn+2)/((1+β)(2+β)²) + φ(1−φ) + βψ(1−ψ)`, where `φ` and
  `ψ` are the fractional parts of `μ = β(n−1)/((1+β)(2+β))` and `ν = (n−1)/(1+β)`. So both
  strategies are optimal and this is `n(n−1)` times the value.
- `KNGaps.KuhnWorth2Value.cor_value` (Corollary 3, rational `β > 0`, `n ≥ n₀(β)`): `x_n` and
  `y_n` are optimal with `n(n−1)V(n) = κ_β(n) − βn(β(n−1)+2)/((1+β)(2+β)²)`; the value per deal
  differs from `−β²/((1+β)(2+β)²) − 2β/((1+β)(2+β)²n)` by between `0` and `(1+β)/(4n(n−1))`, an
  explicit form of the paper's `O(1/n²)`; `KNGaps.KuhnWorth2Value.kappaB_periodic`: `κ_β` has
  period `D₂(β)`.

### The bet 1: Theorem 6

- `valueSum_one`: for `β = 1` the value of Theorem 2 is `N(n) = κ − n(n+1)/18`, with `κ` equal to
  `1/2`, `1/9`, `1/2`, `1/3`, `11/18`, `1/3` as `n ≡ 0, …, 5 (mod 6)`.
- `theorem4` (the bet 1, `n ≥ 3`, probabilities in any ordered field with floor): `y_n` is a
  strategy, no strategy of the first player wins more than `N(n)` against it, and the first player
  has a strategy that wins at least `N(n)` against every strategy. So `n(n−1)V(n) = N(n)` and
  `y_n` is optimal. For `n ≥ 7` this is Theorem 2; for `n = 3, …, 6` it is an exact computation,
  and `theorem4_xhat` shows that the strategy `x̂_n` of the paper is optimal there.
- `KNGaps.KuhnXhatThm.xhat_optimal` (Theorem 6 as stated, every `n ≥ 3`): the strategy `x̂_n` of
  Table 2 of the paper (`xhat' n`) is a strategy and guarantees `N(n)` against every strategy of
  the second player, so with `theorem4` the pair `x̂_n`, `y_n` is optimal. The proof needs no
  computer check: `x̂_n` uses only best actions against `y_n` by Lemma 14 (`Kuhn.his`) for
  `n ≥ 7`, and the sign conditions that make `y_n` a best reply to `x̂_n` are integer identities
  checked by `omega` for every `ℓ`, one lemma per residue mod 18; for `n = 3, …, 6` it agrees
  with the strategy of `theorem4_xhat`.

### Play without randomisation for the bet 1: Lemmas 17 and 18, Theorems 7 and 8, Corollary 9

`IsPure1` and `IsPure2` are strategies without randomisation. `IsOpt1 n x` says that `x` wins at
least `N(n)` against every strategy of the second player, and `IsOpt2 n y` that no strategy of the
first player wins more than `N(n)` against `y`; by `theorem4`, these are the optimal strategies.

- `support_of_opt`, `support_of_value`: an optimal strategy of each player uses, against an
  optimal strategy of the other, only actions that are best card by card.
- `KNGaps.KuhnLemInteger.lemma_integer` (Lemma 18): (i) and (ii) `n(n−1)` times the guarantee of a
  pure strategy of either player is a whole number; (iii) for `n ≥ 3` a pure optimal strategy
  forces `N(n)` to be whole; (iv) `N(n)` is whole if and only if `n ≡ 1, 7, 11, 13` or
  `15 (mod 18)` (`KNGaps.KuhnLemInteger.N1_int_of_mod`). The forms that the proofs of Theorems 7
  and 8 use are `mod18_of_pure1` and `mod18_of_pure2`.
- `calls_total` (Lemma 17, any bet in any ordered field): for strategies of the two players that
  are best replies to each other, under the conditions of the lemma at a card `P`, the second
  player calls with total probability `λ = 2(n−1)/(2+β)`. `lemma5` is the form for the bet 1 that
  the proof of Theorem 8 uses, with total probability `2(n−1)/3`.
- `theorem5_blocks` (Theorem 7, the strategies): for `n = 18ℓ + 1`, `18ℓ + 11` and `18ℓ + 13`
  (`n ≥ 3`), the pure strategy `blk` that bets with the lowest `p` cards, checks and folds with
  the next `q`, checks and calls with the next `s` and bets with the highest `t`, with
  `(p, q, s, t)` equal to `(2ℓ, 4ℓ+1, 6ℓ, 6ℓ)`, `(2ℓ+1, 4ℓ+3, 6ℓ+4, 6ℓ+3)` and
  `(2ℓ+1, 4ℓ+4, 6ℓ+5, 6ℓ+3)`, is optimal. `KNGaps.KuhnXhatThm.xhat_blocks` and
  `KNGaps.KuhnXhatThm.xhat_pure` show that for these `n` the strategy `x̂_n` is this block
  strategy and is pure.
- `theorem5` (Theorem 7): for `n ≥ 3`, the first player has an optimal strategy without
  randomisation if and only if `n ≡ 1, 11` or `13 (mod 18)`.
- `theorem6_yn`, `theorem6` (Theorem 8): for `n ≥ 3`, the second player has an optimal strategy
  without randomisation if and only if `n ≡ 1 (mod 6)`, and then `y_n` is one.
- `equilibrium_iff_opt`: a pair of strategies, each a best reply to the other against all mixed
  strategies, is a pair of optimal strategies, and conversely.
- `corollary2` (Corollary 9): for `n ≥ 3`, the game has an equilibrium in pure strategies
  (`HasPureEquilibrium`) if and only if `n ≡ 1` or `13 (mod 18)`.

No statement was found false.

### Play without randomisation for every bet: Theorems 4 and 5

Here `β > 0` lies in any ordered field with a floor function, except where it is rational.
`OptX n β x` and `OptY n β y` say that a strategy guarantees `valueSum n β` (Theorem 2); `X = ⌊μ⌋`,
`Y = ⌊ν⌋`, `d₁ = X + 1` and `d₂ = n − Y`.

- `theorem2` (Theorem 4): for `n ≥ n₁(β) = max(n₀(β), (1+β)(2+β)²/β² + (β+4)/2)`, the second
  player has an optimal strategy without randomisation if and only if `μ` and `ν` are whole
  numbers; `theorem2_yn`: then `y_n` is one. `nu_not_int`: for an irrational bet `ν` is never
  whole (`n ≥ 2`). `theorem2_rat`: for a rational bet the condition is `D₂(β) ∣ n − 1`, with
  `D₂` the least common denominator of `h = β/((1+β)(2+β))` and `1 − k = 1/(1+β)`.
- `canon` and `CValid`: the canonical pure strategies of the first player, with parameters
  `b_L`, `k_M`, `b_H`, `a₁` and `a₂` as in the paper. `Good n β X Y φ ψ b_L k_M b_H a₁ a₂` says
  that a canonical strategy meets the conditions of Theorem 5(a): `a₁` checks and calls only if
  `φ = 0`, `a₂` checks and folds only if `ψ = 0`, `β b_H = (2+β) b_L`, and the conditions on `w`
  at `d₁ − 1, d₁, d₁ + 1, d₂ − 1, d₂, d₂ + 1` (`Crit`, written in closed form;
  `wcond_iff` shows that they are the conditions on `w` computed from Lemma 1).
- `theorem3a` (Theorem 5(a), `n ≥ n₀(β)`): the first player has an optimal strategy without
  randomisation if and only if some canonical strategy meets the conditions (`PureCond`);
  `canon_optX`: such a canonical strategy is optimal. The two directions are `canon_saddle`
  (a canonical strategy that meets the conditions and `y_n` use only best actions against each
  other) and `pure_canon` (a pure optimal strategy gives such a canonical strategy, with the same
  actions at `d₁` and `d₂` and the same number of each action in each group).
- `good_bounds`: the bounds of the proof of Theorem 5(b): such a strategy does not check and call
  at `d₁`, `k_M ≤ k_H`, `k_M ≥ μ − (2+3β)/(2+2β)`, `M − k_M ≥ βμ − (2+β)/(1+β)` and
  `ν − μ − 3 − 3/(1+β) < b_H ≤ ν − μ + (2+3β)/(2+2β)`.
- `pureCond_shift` (Theorem 5(b), general form): for `n ≥ n₂(β)` and any `s` for which `hs`,
  `(1−k)s`, `as` and `(1−e)s` are whole numbers, `PureCond n β ↔ PureCond (n + s) β`.
- `theorem3b` (Theorem 5(b)): for a rational bet and `n, n' ≥ n₂(β)` with
  `n ≡ n' (mod L(β))`, the first player has an optimal strategy without randomisation for `n`
  cards if and only if there is one for `n'` cards. `L(β)` (`Lper`) is the least common
  denominator of the five thresholds `a, g, e, h, k`, and `n₂(β)` (`n2`) is the paper's bound.
- `pureCond_of_whole` (Theorem 5(c), general form): if `μ`, `ν` and `2μ/(2+β)` are whole numbers
  (`n ≥ n₀(β)`), the canonical strategy with `a₁` check and fold, `a₂` check and call,
  `b_L = 2μ/(2+β)`, `k_M = μ − 1` and `b_H = ν − μ` meets the conditions.
- `theorem3c` (Theorem 5(c)): for a rational bet and `n ≥ n₀(β)` with `L(β) ∣ n − 1`, the first
  player has an optimal strategy without randomisation.

No statement was found false.

### Differences from the paper

- The paper proves that `x̂_n` is optimal (Theorem 6), and with it the pure strategies of Theorem 7,
  with the checks of the paper's program `kuhn_verify.py` for every `ℓ` beyond a bound and an exact
  computation below it. Here the block strategies are proved optimal directly, for every `ℓ`: they
  are best replies to `y_n` by Lemma 14 (`his`), and `y_n` is a best reply to them because `z` and
  `w`, counted card by card, have the required signs (`theorem5_blocks`).
- For `n ≡ 7` and `15 (mod 18)` the paper takes the first player's best actions against `y_n`
  from `kuhn_verify.py`. Here they are derived from Lemma 1, with the strict inequalities that the
  proof needs (`no_pure7`, `no_pure15`).
- For `n ≡ 11` and `15 (mod 18)` the paper applies Lemma 17 with `x̂_n` and signs of `z` and `w`
  confirmed by `kuhn_verify.py`. Here it is applied with `x_n` of Theorem 2 and `P = 2ℓ + 1`
  (`xn_lemma5`), for every `ℓ`; at `n = 11` the bound `w(P) < 0` fails for `P = ⌈π⌉ = 2`, so the
  choice of `P` matters.
- Lemma 18 is proved through pure best replies (`bestX`, `bestY`): against a pure strategy the
  opponent has a pure best reply, and two pure strategies give a whole number of chips over the
  deals (`pure_int`).
- Theorem 4 is proved by a shorter route. With the paper's choice of `P = ⌈π⌉`, every optimal
  strategy of the second player calls with total probability `λ` (`calls_total`), and the
  comparisons at card `n`, at `d₂ + 1` and between `d₁` and `d₂` then show that it bets with
  probability exactly `φ` at `d₁` and `ψ` at `d₂` (`core`, `bet_d1_d2`). So only its bets need to
  be free of randomisation, and the fact that `λ` is then a whole number is not used.
- In Theorem 5(a) the paper's rearrangement of actions within each group is replaced by a direct
  comparison: for a pure best reply `x` to `y_n` and the canonical strategy with the same totals,
  `w` agrees at `d₁ − 1`, `d₁` and `d₂`, is at least as large at `d₁ + 1` and `d₂ − 1`, and at most
  as large at `d₂ + 1` (`pure_canon`); `w` at the other cards follows from monotone chains
  (`canon_saddle`).
- Theorem 5(b) is proved through a shift by any `s` that moves `d₁`, `M` and `T` by whole
  numbers, not only by `L`, so no induction on the number of periods is needed. Both directions
  of the shift use `n ≥ n₂(β)`: the bounds of `good_bounds` give `k_M`, `M − k_M` and `k_H`
  positive, which makes the indicators in `w(d₁ + 1)`, `w(d₂ − 1)` and `w(d₂ + 1)` the same for
  `n` and `n + s`. The paper's step "we may assume that `a₁` checks and folds" is not needed:
  `b_L ≤ μ − 1 < ⌊μ⌋` already makes the shifted-back strategy canonical whatever `a₁` is.
- Theorem 5(c) is stated for `n ≥ n₀(β)`, the standing assumption of Theorem 5.

### What play without randomisation is worth for the bet 1: Theorems 10 and 12, Corollaries 11 and 13, Lemmas 19 to 23

`V₁(n)` and `V₂(n)` are stated as certificates over pure strategies: a pure strategy that
guarantees the number, and against every pure strategy of the other player a pure reply that holds
it to the number.

- `KNGaps.KuhnWorth1Thm.thm_worth` (Theorem 10, `n ≥ 3`): the paper's block strategy `x¹_n`
  (`x1 n`) guarantees `⌊N(n)⌋ − δ(n)` against every strategy of the second player, and every pure
  strategy of the first player is held to at most that by a pure reply. So
  `n(n−1)V₁(n) = ⌊N(n)⌋ − δ(n)`.
- `KNGaps.KuhnWorth1Thm.cor_worth` (Corollary 11): `N(n) − n(n−1)V₁(n) = c(n mod 18)`, with the
  table of the paper; `0 ≤ c ≤ 3/2`, with equality only at `n ≡ 16`.
- `KNGaps.KuhnWorth1Upper.lemma_near` (Lemma 19), for every strategy of the first player, not only
  pure ones, through the identity `KNGaps.KuhnWorth1Upper.guar_eq`, and every optimal strategy of
  the second player with rational probabilities; `KNGaps.KuhnWorth1Upper.no_floor6`,
  `KNGaps.KuhnWorth1Upper.no_floor16`: for `n ≡ 6, 16 (mod 18)` no pure strategy guarantees
  `⌊N(n)⌋`. `KNGaps.KuhnWorth1.guar_blk` is the exact guarantee of every block strategy in closed
  form.
- `KNGaps.KuhnBet2LemBlocks.lemma_threshold` (Lemma 20), for every rational bet `β ≥ 0`, which is
  more than the paper states (the bet 1), and with only the calls of `y` required to be 0 or 1:
  calling with the `C` highest cards (`callTop n y`) does not increase `W_B` at any card, leaves
  `W_K` and `W_F` unchanged and does not increase the best payoff, and `callTop` is pure when `y`
  is.
- `KNGaps.KuhnBet2LemBlocks.lemma_twoblocks` (Lemma 21, the bet 1): for a betting set `T` and a
  whole number `μ` with `τ ≤ 4μ + 1` and `4μ ≤ τ + 2`, `max(W_K, W_F)` against the two blocks `T'`
  (`betTwo`) is at most its value against `T` at every card. Lemmas 20 and 21 are combined, as the
  proof of Theorem 12 uses them, in `KNGaps.KuhnBet2LemBlocks.reduction`.
- `KNGaps.KuhnBet2LemReduced.lemma_reduced` (Lemma 22, the bet 1): (a)–(d) as exact payoffs of
  explicit pure strategies (`xcheck`) and, in (d), of the best reply `bestX`, which no strategy
  beats; it takes the hypothesis `C ≤ n`, which the paper leaves implicit, as `C` counts cards.
  `Σ` and `Σ'` are finite sums, and any truncation that contains their positive terms gives the
  same value (`KNGaps.KuhnBet2LemReduced.Sig_eq`, `KNGaps.KuhnBet2LemReduced.Sig'_eq`).
- `KNGaps.KuhnBet2LemBound.lemma_bound` (Lemma 23, the bet 1): under the paper's hypotheses
  `n ≥ 32` and `μ₀ ≥ 11` for every `δ`, with `Γ₁` in `[1, 12]` and `ρ` the least value over all
  whole `v` (`KNGaps.KuhnBet2LemBound.rho_attained`); the check of small `v` is proved for every
  `v`. The hypothesis `n ≥ 32` is redundant: `μ₀ ≥ 11` holds for all four `δ` if and only if
  `n ≥ 63` (`KNGaps.KuhnBet2LemBound.mu0_hyp_iff`). For one `δ` at a time,
  `KNGaps.KuhnBet2LemBound.bound_delta` needs `μ₀ ≥ 11` only for the strategy's own `δ`.
- `KNGaps.KuhnWorth2.thm_worth2` (Theorem 12, `n ≥ 3`, `n ≠ 8`, `n = 6k + s`): the reduced strategy
  `(C, μ, ν) = starF k s` of the second player is pure and holds the first player to
  `−2k² + ε_s`, and against every pure strategy of the second player the first player's pure best
  reply wins at least that. `KNGaps.KuhnWorth2.thm_worth2_eight`: the same for `n = 8` with the
  value `−2` and `(C, μ, ν) = (5, 1, 3)`.
- `KNGaps.KuhnWorth2.cor_worth2` (Corollary 13): `n(n−1)V₂(n) − N(n)` is the affine function of
  the table by `n mod 6`, and `3/2` at `n = 8`.

Differences from the paper:

- Theorem 10 needs no computer check. The paper's checks with `kuhn_worth.py` are replaced by the
  closed form `guar_blk` and one polynomial identity for each residue mod 18, and the lists of
  best actions against `y_n` for `n ≡ 6, 16` are proved for every size. The paper's best reply
  `y¹_n` is replaced by the second player's best reply card by card.
- In Theorem 12 Lemma 23 is applied with the exact `μ = μ₀ − 1` instead of the bound 10, so the
  symbolic argument (`KNGaps.KuhnWorth2Arith.arith_large`) covers `n ≥ 30`; the decks
  `3 ≤ n ≤ 30` are checked in the kernel (`KNGaps.KuhnWorth2Arith.checks_small`,
  `decide +kernel`, about 90 seconds). The proof uses Lemma 22 as a lower bound for every reduced
  strategy, without the paper's provisos on `C`, and Lemma 21 card by card with a different case
  split. The lower bound needs only that the second player's strategy is pure. No proof uses the
  programs of the paper's appendix.

### All optimal strategies, and what randomisation is worth for every bet: Theorems 24 and 27, Corollary 25 and Lemma 26

`KNGaps/KuhnAll.lean` collects Theorem 24, Corollary 25 and Lemma 26, and its header lists the
declarations of all four results. The declarations below without a namespace are in
`KNGaps.KuhnAllMain` for Theorem 24, Corollary 25 and Lemma 26, and in `KNGaps.KuhnWorthBets` for
Theorem 27.

- `lem_mixed` (Lemma 26), for `β > 0` and `n ≥ n₁(β)`: `0 < r_L < r_H < 1` and `0 < r_M < 1`; the
  paper's `x°_n` (`KNGaps.KuhnAll.xo`) is a strategy; `x°_n` and `y_n` are best replies to each
  other against every strategy; and against `x°_n` the functions `z` and `w` of Lemma 1(b) have the
  signs of the lemma, with `w(d₁) = w(d₂) = 0`.
- `thm_all_a` (Theorem 24(a)), for `β > 0` and `n ≥ n₁(β)`: a strategy of the second player is
  optimal if and only if it satisfies the conditions of the paper (`KNGaps.KuhnAll.CondA`): it bets
  after a check as `y_n` does, folds to a bet with every card up to `d₁`, calls with every card
  above `d₂`, and its calls satisfy `Γ(d₂) = μ + ψ`, `γ(d₂) ≥ ψ` and the inequalities of the paper
  for `d₁ < c < d₂`. Its optimal strategies form a polytope of dimension `d₂ − d₁ − 1`.
- `thm_all_b` (Theorem 24(b)): the same for the first player, with the conditions
  `KNGaps.KuhnAll.CondB` and the dimension `n − 2 + ε(φ) + ε(ψ)`, where `φ` and `ψ` are the
  fractional parts of `μ` and `ν` (`Int.fract`) and `ε` is `KNGaps.KuhnAll.eps`.
- `cor_all1` (Corollary 25), for the bet 1 and every `n ≥ 3`: every optimal strategy of the second
  player bets after a check as `y_n` does, and the second player's optimal strategy is unique if and
  only if `n = 3`; for `n ≥ 21` the first player's optimal strategies form a polytope of dimension
  `n − 4`, `n − 2` or `n` according to the residue of `n` mod 6, as in the paper. A first line adds
  that the first player has an optimal strategy and that `y_n` is optimal, so that the game has the
  value `valueSum n 1 / (n(n−1))`.
- `thm_worthbets_a` (Theorem 27(a)), for every rational bet `β > 0` and every `n ≥ n₃(β)`:
  `n(n−1)(V(n) − V₁(n)) ≤ C₁(β)`. `V`, `V1` and `V2` are the value and the best guarantees without
  randomisation, over strategies with real probabilities: by `V_isGreatest_isLeast`, for
  `n ≥ n₀(β)` `V(n)` is the largest guarantee and the least concession and `n(n−1)V(n)` is the sum
  of Theorem 2, and by `V1_isGreatest` and `V2_isLeast` the other two are attained. `C1` and `n3`
  are `C₁(β)` and `n₃(β)`, the latter the least `n` that satisfies the conditions `N3` of the proof;
  `thm_worthbets_a_div` writes `C₁(p/q)` out, and `worthbets_one` and `worthbets_two` give the bets 1
  (from `n = 49`) and 2 (from `n = 37`).
- `thm_worthbets_b` (Theorem 27(b)), for every real bet `β > 0` and every `n ≥ n₀(β)`:
  `n(n−1)(V₂(n) − V(n)) ≤ max(2, β) n`. `worth_first` and `worth_second` give the orders `1/n²` and
  `1/n` per deal, and `irrational_whole` shows that for an irrational bet no whole numbers `b_L` and
  `b_H` other than 0 satisfy `βb_H = (2+β)b_L`. Both bounds also hold as certificates, for
  probabilities in any ordered field with a floor function (`cert_a`, `cert_b`).

Differences from the paper:

- For `4 ≤ n ≤ 20` the proof of Corollary 25 takes checks from the paper's program. The formal
  proof replaces them by closed forms valid for the bet 1 and every `n ≥ 4`, with the decks of four
  to six cards computed exactly.
- The program `kuhn_worth_bets.py`, with which the paper checks the strategies of the proof of
  Theorem 27 for some bets and deck sizes, is not used: the formal proof covers every rational bet
  and every `n ≥ n₃(β)`.

## What to read

- [`KuhnLean/Kuhn/Defs.lean`](KuhnLean/Kuhn/Defs.lean): the game (`dealPayoff`, `payoff`),
  strategies (`IsFirst`, `IsSecond`), the strategies `x_n` (`xn`) and `y_n` (`yn`), and
  `valueSum`.
- The statements of `theorem1` (in `Value.lean`, with the definition `n0`) and of `theorem4` and
  `theorem4_xhat` (in `Bet1.lean`, with `N1`, `kappa1` and `xhat`).
- The definitions at the top of `Pure.lean` (`IsPure1`, `IsPure2`, `IsOpt1`, `IsOpt2`) and the
  statements of `theorem6` (in `Second1.lean`) and of `theorem5_blocks`, `theorem5`,
  `HasPureEquilibrium` and `corollary2` (in `First1.lean`).
- The statements of `theorem2` and `theorem2_rat` (in `Second.lean`, with `OptX`, `OptY`, `n1`
  and `D2`), of `canon`, `CValid`, `Crit`, `Good`, `PureCond` and `theorem3a` (in `First.lean`),
  and of `n2`, `Lper`, `theorem3b` and `theorem3c` (in `Periodic.lean`).
- The statements of the declarations of the table in `KuhnLean/KNGaps/Kuhn*.lean`; for Results 24
  to 27, `KNGaps/KuhnAll.lean` and `KNGaps/KuhnWorthBets.lean` with the definitions in
  `KuhnAllDefs.lean` (`xo`, `CondA`, `CondB`, `Opt1`, `Opt2`, `eps`), `KuhnAll1B.lean`
  (`IsPolytope`) and `KuhnWorthBetsN.lean` (`C1`, `n3`).

| File | Contents |
|---|---|
| `Payoff.lean` | Lemma 1; best replies and saddle points |
| `Overlap.lean` | Overlap lengths: the sums of the strategies' probabilities over runs of cards |
| `Replies.lean` | Lemmas 14 and 16 in the forms under `Hyp` |
| `Value.lean` | `Hyp` for `n ≥ n₀(β)`, the sum of the best payoffs over the cards, Theorem 2 |
| `Bet1.lean` | The value for the bet 1 (`theorem4`) |
| `Pure.lean` | Pure and optimal strategies, pure best replies, Lemma 18 |
| `Second1.lean` | Lemma 17 for the bet 1, the strategy `x_n` for `n ≡ 11, 15 (mod 18)`, Theorem 8 |
| `First1.lean` | The block strategies, Theorem 7, Corollary 9 |
| `Second.lean` | Total calls (Lemma 17), the bets at `d₁` and `d₂`, Theorem 4 |
| `First.lean` | Canonical strategies, Theorem 5(a) |
| `Periodic.lean` | The shift and the bounds, Theorem 5(b) and (c) |
| `KNGaps/KuhnLemHis.lean`, `KuhnLemMasses.lean`, `KuhnLemHer.lean`, `KuhnLemInteger.lean` | Lemmas 14, 15, 16 and 18 as stated |
| `KNGaps/KuhnXhat.lean`, `KuhnXhatThm.lean` | The strategy `x̂_n` and Theorem 6 |
| `KNGaps/KuhnWorth1.lean`, `KuhnWorth1Upper.lean`, `KuhnWorth1Thm.lean` | Lemma 19, Theorem 10, Corollary 11 |
| `KNGaps/KuhnBet2LemBlocks.lean`, `KuhnBet2LemReduced.lean`, `KuhnBet2LemBound.lean` | Lemmas 20 to 23 |
| `KNGaps/KuhnWorth2Arith.lean`, `KuhnWorth2.lean` | Theorem 12, Corollary 13 |
| `KNGaps/KuhnWorth2Value.lean` | Corollary 3 |
| `KNGaps/KuhnAllDefs.lean`, `KuhnMixed.lean` | The strategy `x°_n`, the conditions of Theorem 24, Lemma 26 |
| `KNGaps/KuhnAllA.lean`, `KuhnAllB.lean`, `KuhnAllB1.lean`, `KuhnAllB2.lean` | Theorem 24(a) and (b) |
| `KNGaps/KuhnAll1A.lean`, `KuhnAll1B.lean`, `KuhnAll1.lean` | Polytopes and their dimensions, Corollary 25 |
| `KNGaps/KuhnWorthBetsN.lean`, `KuhnWorthBetsA.lean`, `KuhnWorthBetsB.lean`, `KuhnWorthBets.lean` | `C₁(β)` and `n₃(β)`, Theorem 27(a) and (b) |
| `KNGaps/KuhnAll.lean` | Theorem 24, Corollary 25 and Lemma 26 without hypotheses; the declarations of Results 24 to 27 |
| `CheckValue.lean` | Brute-force check of Theorem 2 for small `n` (not part of the build) |
| `CheckFirst.lean` | `D₂`, `L`, `n₂` and the remainders of Table 1 (not part of the build) |

`lake env lean KuhnLean/Kuhn/CheckValue.lean` (about 30 seconds) checks, for the bets 1–5, 1/2,
3/2, 2/3 and 5/2 and the 30 deck sizes from `n₀(β)` on, that `x_n` and `y_n` are strategies, that
the most the first player can win against `y_n` and the least the first player wins with `x_n`,
each computed from `dealPayoff` card by card, are equal, and that both equal the value of
Theorem 2.

`lake env lean KuhnLean/Kuhn/CheckFirst.lean` (about 10 seconds) computes `D₂`, `L` and `⌈n₂⌉`
for the bets 1/2, 1, 2, 3 and 4, and evaluates a Boolean copy of the condition of Theorem 5(a) for
the deck sizes from `n₂` to `n₂ + 2L − 1`. It finds the table's values (15, 75, 48), (6, 18, 27),
(6, 12, 25), (20, 100, 39) and (15, 45, 55), the table's remainders mod `L` (1, 31, 58; 1, 11, 13;
1, 3, 7, 10; 1, 53; 1, 4, 11, 42), and the condition periodic with period `L` there.

## Checking the proofs

The proofs are checked with Lean `v4.37.0-rc1` and Mathlib at commit `31ce06ea`, fixed by
`lean-toolchain` and `lake-manifest.json`. Install Lean with
[elan](https://github.com/leanprover/elan), then, in this folder:

```bash
lake exe cache get        # download the compiled Mathlib
lake build                # checks every proof
lake env lean Verify.lean # prints the statements and the axioms used
```

`Verify.lean` prints the statements of the 43 declarations that the paper names, in the order in
which it names them, and the axioms that these and 103 further declarations of these files depend
on. Every line of axioms reads `[propext, Classical.choice, Quot.sound]`, the standard axioms of
Lean and Mathlib, with no exception. No line shows `sorryAx`, and no proof uses `native_decide`.

The library keeps the name `KuhnLean` of the formalisation from which these files are taken; it
holds the 44 files of it that this paper needs. The three files `Check*.lean` of `KuhnLean/Kuhn/`
are not part of the build: they are run by hand, as "What to read" says.
