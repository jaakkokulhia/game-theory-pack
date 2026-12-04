# Solutions to twenty-eight problems on von Neumann poker: the Lean formalisation

This folder is a Lean 4 project with the proofs of the results of the paper *Solutions to
Twenty-Eight Problems on von Neumann Poker*: all 79 of its theorems, lemmas, propositions and
corollaries. The paper marks every verified result with the name of its declaration and lists these
results, with their declarations, before its references.

The paper merges five earlier papers, for which the formalisation was written, and this file
describes it in five parts, one for each:

| Part | Chapters of the paper | Earlier paper | Folders in `KuhnLean/` |
|---|---|---|---|
| A | 3 to 5 | *Finite von Neumann Poker: The Value for Every Deck Size and Optimal Play Without Randomisation* | `VonNeumann`, `KNGaps`, `VNGeneral` |
| B | 6 to 8, 10 and 15 | *Von Neumann Poker with Arbitrary Hand Distributions, Suits, Several Bets and a Raise* | `VNGeneral` |
| C | 9 | *Von Neumann Poker with Dependent Hands* | `VNGeneral` |
| D | 11 and 12, Section 21.1 | *Newman's Poker with Finitely Many Cards, and a Three-Player Model* | `Newman`, `KNGaps` |
| E | 13, 14 and 16 to 21 | *Open Questions on von Neumann's Poker* | `VNOpen` |

Parts A to D were written for the earlier papers: they use the numbers of those papers, and in them
"the paper" is the earlier paper. The numbers of Part A are also those of Chapters 3 to 5 of this
paper; for Parts B, C and D the tables at the end of [`../README.md`](../README.md) give the numbers
in this paper. Part E uses the numbers of this paper. The comments in the Lean files of Parts A to D
refer to the earlier papers.

## Part A: finite von Neumann poker

*Finite von Neumann poker: the value for every deck size and optimal play without
randomisation.* The declarations are in `KuhnLean/VonNeumann/` (namespace `VonNeumann`), in the
files `VNFiniteLemmas.lean`, `VNFiniteLine.lean`, `VNFiniteSecond2.lean` and `VNFiniteWorth1.lean`
of `KuhnLean/KNGaps/` (namespace `KNGaps.<File>`), and, for Theorems 15 and 16 and Lemma 27, in
`KuhnLean/VNGeneral/` (namespace `VNGeneral.<File>`).

### The game

The cards are `1, …, n` with `n ≥ 2`, dealt one to each player; all `n(n−1)` ordered deals count.
The bet is `b > 0`. The first player checks (the higher card wins 1) or bets. After a bet the
second player folds (the first player wins 1) or calls (the higher card wins `b + 1`). An
equilibrium is a pair of strategies, each a best reply to the other against all mixed deviations.
`V(n)` is the value, and `V₁(n)` and `V₂(n)` are the most that the first player guarantees and the
least that the second player concedes with a strategy without randomisation.

### The results

Every theorem, lemma, proposition and corollary of the paper, 27 results in all, is marked with a
declaration; the remarks are not numbered. The table gives, in full, the declaration that the
paper names, and the conditions under which it is verified. Other names are relative to the
namespace `VonNeumann` unless the text gives another namespace or file.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Lemma 1 | `lem:comparisons` | `KNGaps.VNFiniteLemmas.lemma1` | (a), (b) and (c) in one statement, card by card; no hypothesis |
| Theorem 2 | `thm:main` | `VonNeumann.theorem1b_rat` | (b) for a rational bet; (a) `theorem1a_rat`, (c) `theorem1c_rat` and `theorem1c_small`, irrational bets `theorem1a_irrational` and `theorem1b_irrational` |
| Corollary 3 | `cor:continuous` | `VonNeumann.corollary1_rat` | also `corollary1_gen`, for a bet in any ordered field |
| Theorem 4 | `thm:value` | `KNGaps.VNFiniteLine.theorem2_full` | over `ℝ`, the value read off the equilibria; for a whole bet the formula with `κ_b` for every `n ≥ 2`, where the paper has `n > 2 + b/2` |
| Proposition 5 | `prop:bound` | `VonNeumann.Closed.prop_bound` | hypothesis `hv`, an `IsLeast` naming `n(n−1)V(n)` as the least value of `U_n` on `[0, n]` (it exists by `theorem2`); `n ≥ 1` |
| Theorem 6 | `thm:second` | `KNGaps.VNFiniteLemmas.theorem3_full` | in upper-value form (`IsOptimal2`), which over `ℝ` is the value by Theorem 4 |
| Theorem 7 | `thm:kappa` | `VonNeumann.Kappa.theorem4a` | (a); (b) `Kappa.theorem4b`, (c) `Kappa.theorem4c` |
| Theorem 8 | `thm:worth2` | `VonNeumann.theorem5_pure` | the first statement, for `n ≥ 1`; the later parts take `IsLeast` hypotheses naming `n(n−1)V` and `n(n−1)V₂` at the two deck sizes |
| Theorem 9 | `thm:worth1` | `KNGaps.VNFiniteWorth1.theorem6` | over `ℝ`, the worth read off the equilibria |
| Theorem 10 | `thm:closed` | `VonNeumann.Closed.closed_formula` | also `Closed.valueSum_closed`, `Closed.closed_candidates` |
| Corollary 11 | `cor:kappa` | `VonNeumann.Closed.cor_kappa` | hypothesis `hM`, an `IsLeast` naming `M_n` (it exists by `Closed.closed_formula`) |
| Proposition 12 | `prop:families` | `VonNeumann.Kappa.prop2_odd` | odd `b`; even `b` is `Kappa.prop2_even` |
| Theorem 13 | `thm:second2` | `KNGaps.VNFiniteSecond2.theorem8_full` | over `ℝ`; `n(n−1)V₂(n)` and `M_n` are named inside the statement |
| Theorem 14 | `thm:first1` | `KNGaps.VNFiniteLine.theorem9` | over `ℚ`; the small bets and deck sizes by evaluation in the kernel |
| Theorem 15 | `thm:strip` | `VNGeneral.Strip.strip` | every real `b > 0` and every `n ≥ 2` |
| Theorem 16 | `thm:worth` | `VNGeneral.WorthD.worth_c` | (c); (e) under its hypothesis that the partial quotients of `2/b` are bounded |
| Lemma 17 | `lem:shape` | `KNGaps.VNFiniteLemmas.lemma2` | `S` pure, `γ` any strategy |
| Lemma 18 | `lem:degenerate` | `KNGaps.VNFiniteLemmas.lemma3_full` | (i)–(v) for every representation of `S` by two blocks, and the converse |
| Lemma 19 | `lem:main` | `KNGaps.VNFiniteLemmas.lemma4` | (a), (b) and (c) |
| Lemma 20 | `lem:threshold` | `VonNeumann.betGain_gammaC_le` | |
| Lemma 21 | `lem:U` | `KNGaps.VNFiniteLemmas.lemma6` | the value against `γ_C` and both one-sided slopes at every `C` |
| Lemma 22 | `lem:lattice` | `VonNeumann.lattice_sum` | |
| Lemma 23 | `lem:blocks` | `VonNeumann.exists_block_eq_V1` | every real `b > 0` and every `n` |
| Lemma 24 | `lem:guarantee` | `VonNeumann.guarantee_block_eq` | both signs of `σ` |
| Lemma 25 | `lem:line` | `KNGaps.VNFiniteLine.lemma10` | `b ≥ 0` suffices |
| Lemma 26 | `lem:sigmapos` | `KNGaps.VNFiniteLine.lemma11_full` | the first part for every `p`; the last sentence over `ℚ` |
| Lemma 27 | `lem:Q` | `VNGeneral.StripCommon.lemQ_c` | (c); (a) and (b) are separate declarations |

The proofs use no `sorry` and no `native_decide`. The proof of Theorem 2(b) uses no minimax
theorem, and the characterisation behind Theorem 2 is proved for a bet in any ordered field. That
an equilibrium exists is derived from Sion's minimax theorem, which is in Mathlib. The entries of
Tables 2, 3 and 5 were computed by programs and are not verified; the remark after Theorem 16 that
the partial quotients are bounded for a quadratic irrational is not formalised.

#### Lemmas 1 and 17 to 19: comparisons and the shape of equilibria

- `KNGaps.VNFiniteLemmas.lemma1` (Lemma 1): the changes `Δ(c)` (`betGain`) and `z(d)`
  (`callGain`) and their increments, card by card. The earlier forms are `payoff_sub_beta`,
  `payoff_eq_betGain`, `payoff_sub_gamma`, `payoff_eq_callGain`, `betGain_succ` and
  `callGain_succ` in `Comparisons.lean` and `Shape.lean`.
- `KNGaps.VNFiniteLemmas.lemma2` (Lemma 17): a pure strategy that belongs to an equilibrium with
  any strategy of the second player bets with two blocks of cards, the lowest and the highest.
- `KNGaps.VNFiniteLemmas.lemma3_full` (Lemma 18): the degenerate cases (i)–(v), for every
  representation of the strategy by two blocks, and the converse for `n ≤ 2 + b/2`.
- `KNGaps.VNFiniteLemmas.lemma4` (Lemma 19): the conditions (E1) and (E2) in the main case, parts
  (a), (b) and (c); the forms that the proof of Theorem 2 uses are `necessary` and its relatives in
  `Equilibria.lean`, which take a second-player strategy that may randomise.

#### Theorem 2(b): pure equilibria

- `theorem1b` (whole-number bet `b ≥ 1`): there is an equilibrium in pure strategies if and only
  if `n ≤ 2 + b/2`, or there are whole numbers `s ≥ 1` and `j ∈ {−1, 0, 1}` with
  `Ls + j(b+2)/2 ≤ n ≤ Ls + j(b+2)/2 + 1`, where `L = (b+1)(b+4)/gcd(b,2)`.
- `theorem1b_rat` (rational bet `b = u/v` in lowest terms): the same, with `h = gcd(u, 2v)`,
  `p₁ = u/h`, `t₁ = (u+2v)/h` and `L = p₁ + (b+2)t₁`.
- `theorem1b_irrational` (irrational real bet): there is an equilibrium in pure strategies if and
  only if `n ≤ 2 + b/2`.
- `hasPureEquilibrium_iff`: the characterisation behind all three, for a bet `b > 0` in any
  ordered field: `n ≤ 2 + b/2`, or there are whole numbers `p ≥ 1`, `t` with `(b+2)p = bt` and a
  whole number `C` with `2(n−p−1) ≤ (b+2)C ≤ 2(n−p)` and `2t−1 ≤ C ≤ 2t+1`.

#### Theorem 2(a) and (c) and Corollary 3: optimal pure strategies of the first player

`IsOptimal n b β`: `β` guarantees the upper value of Theorem 4, the least value of `bestReply`
over the second player's strategies. Over `ℝ` this is the value (`theorem2`). `isOptimal_iff`
shows that `β` is optimal if and only if it belongs to an equilibrium.

- `hasOptimalPure_iff` (any ordered field, `b > 0`): the first player has an optimal pure
  strategy if and only if `n ≤ 2 + b/2`, or there are whole numbers `p ≥ 1`, `t` with
  `(b+2)p = bt` and `Λ − (b+2)/2 ≤ n ≤ Λ + (b+2)/2 + 1`, where `Λ = p + (b+2)t`.
- `theorem1a_rat`, `theorem1a` and `theorem1a_irrational`: Theorem 2(a). For a rational bet the
  condition is `Ls − (b+2)/2 ≤ n ≤ Ls + (b+2)/2 + 1` for some whole `s ≥ 0`; for an irrational
  bet it is `n ≤ 2 + b/2`.
- `theorem1c` (any ordered field) and `theorem1c_rat`: Theorem 2(c), main case. When `n` lies in
  the window of `(p, t)`, the strategy that bets with the cards `1, …, p` and `n−t+1, …, n` is
  the only optimal pure strategy, and `n(n−1)V(n) = p(2n−1−p) − bt²`.
- `theorem1c_small`: Theorem 2(c) for `n ≤ 2 + b/2`. The optimal pure strategies are never
  betting and betting only with card `n`, and `V(n) = 0`.
- `corollary1_gen` and `corollary1_rat`: Corollary 3. For `n = Ls` and `n = Ls + 1` with `Ls`
  whole, the game has an equilibrium in pure strategies and `n(n−1)V(n) = b n(n−1)/((b+1)(b+4))`.

For these results the proofs of Lemmas 17 to 19 (`necessary`) take a second-player strategy that
may randomise.

#### Theorem 4 and Lemmas 20 and 21: the value

`Un n b C = Σ_{i=1}^{n−1} (2i − (b+2)C)⁺ + b Σ_{j=0}^{n−1} (C − 1 − 2j)⁺`. `bestReply n b γ` is
the most the first player can win against `γ`, summed over the deals. `gammaC n k θ` calls with
the `k` highest cards, and with card `n − k` with probability `θ`, so on average it calls with
`C = k + θ` cards.

- `isGreatest_bestReply`: `bestReply n b γ = Σ_c max(Δ(c), 0)` is the greatest payoff against
  `γ`, attained by betting exactly where `Δ(c) > 0`.
- `betGain_gammaC_le` (Lemma 20): against any `γ` with `Σ γ = C`, the gain from betting is at
  least the gain against `γ_C` at every card.
- `KNGaps.VNFiniteLemmas.lemma6` and `bestReply_gammaC` (Lemma 21): `bestReply n b (γ_C) = U_n(C)`
  for `0 ≤ C ≤ n`, and the one-sided slopes of `U_n` at every `C`, as linearity on `[C, C+ε]` and
  on `[C−ε, C]`.
- `theorem2_upper` (Theorem 4, upper-value form, `b > 0` in any ordered field): the least value of
  `bestReply` over the second player's strategies exists and equals the least value of `U_n` on
  `[0, n]`. That minimum is attained at a break point (`0`, `n`, some `2i/(b+2)` with
  `1 ≤ i ≤ n−1`, or an odd whole number below `n`), and `γ_C` attains the least value at every
  minimiser `C`.
- `exists_equilibrium` (minimax, real bet): the game has an equilibrium. This is a corollary of
  Sion's minimax theorem (`Sion.exists_isSaddlePointOn` in Mathlib), applied to the cube of
  strategies in `ℕ → ℝ`.
- `theorem2` (real bet `b > 0`): every equilibrium pays the first player `min U_n = n(n−1)V(n)`,
  and `γ_C` is an optimal strategy at every minimiser `C`.
- `KNGaps.VNFiniteLine.theorem2_full` (Theorem 4 as stated): over `ℝ`, every equilibrium pays
  `U_n(C₀)` at a break point `C₀` (`IsBreak`), an equilibrium exists, and `γ_C` belongs to an
  equilibrium at every minimiser; for a whole bet `b ≥ 1` every equilibrium pays
  `bn(n−1)/((b+1)(b+4)) + κ_b(n mod L)` for every `n ≥ 2`, and `κ_b(0) = κ_b(1) = 0`. Its parts are
  `theorem2`, `KNGaps.VNFiniteLine.theorem2_kappa` and `KNGaps.VNFiniteLine.kappa_zero_one`.

For a general ordered field the results are in upper-value form, because Sion's theorem is
available only over `ℝ`.

#### The shift identity and the periodicity of `κ` (Theorem 4)

- `Un_shift`: if `(b+2)p = bt` and `(b+2)t = m` with whole `p`, `t` and `m`, then
  `U_{n+p+m}(C + 2t) = U_n(C) + p(2n+p−1) + bt²` for `0 ≤ C ≤ 2n/(b+2)`. For a whole-number bet,
  `p = δp = b/g` and `t = δt = (b+2)/g` with `g = gcd(b, 2)`, and `p + m = L = (b+1)(b+4)/g`.
- `isLeast_shift`: `min U_{n+p+m} = min U_n + p(2n+p−1) + bt²`.
- `kappa_periodic` (whole bet `b ≥ 1`):
  `κ_b(n) = n(n−1)V(n) − b n(n−1)/((b+1)(b+4))` satisfies `κ_b(n + L) = κ_b(n)` for every `n`.
  The paper states this for `n > 2 + b/2`; the proof needs no lower bound on `n`.
- `corollary1` (whole bet `b ≥ 1`): `κ_b(n) = 0` for `n ≡ 0` and `n ≡ 1 (mod L)`, that is,
  `n(n−1)V(n) = b n(n−1)/((b+1)(b+4))` for `n = sL` and `n = sL + 1`.

#### Theorem 6: optimal pure strategies of the second player

`IsOptimal2 n b γ` says that `γ` is a strategy at which `bestReply` takes its least value, and
`HasOptimalPure2 n b` that some pure strategy is optimal in this sense. For a real bet this is
optimality in the usual sense, by `theorem2`. All results hold for `b > 0` in any ordered field
and `n ≥ 2`; the floor and ceiling forms need a `FloorRing`, such as `ℚ` or `ℝ`.

- `KNGaps.VNFiniteLemmas.theorem3_full` (Theorem 6 as stated): the criterion, an optimal strategy
  that calls with the `C` highest cards for a whole `C`, every `n ≤ 2 + b/2` for every real `b`,
  and the periodicity for a whole `b`; its part `KNGaps.VNFiniteLemmas.theorem3_mod` gives the
  periodicity modulo `L`.
- `theorem3_min`: the second player has an optimal pure strategy if and only if `U_n` attains
  its least value on `[0, n]` at a whole number `C`; `γ_C` is then one (`gammaC_whole_isOptimal2`).
- `theorem3_slopes`: this holds if and only if there is no `k < n` with
  `b⌈k/2⌉ < (b+2)A(k)` and `(b+2)A'(k+1) < b⌈k/2⌉`. Here `A(k)` (`cntA`) counts the
  `1 ≤ i ≤ n−1` with `2i > (b+2)k`, and `A'(k+1)` (`cntB`) those with `2i ≥ (b+2)(k+1)`.
  These are the right-hand slope of `U_n` at `k` and the left-hand slope at `k + 1`.
- `theorem3`: the criterion as stated, that is, there is no whole number `k ≥ 1` with
  `⌊(b+2)k/2⌋ + 1 + b⌈k/2⌉/(b+2) < n < ⌈(b+2)(k+1)/2⌉ + b⌈k/2⌉/(b+2)`.
- `theorem3_small`: every `n ≤ 2 + b/2` has the property.
- `theorem3_periodic` (whole bet `b ≥ 1`, `n > 2 + b/2`): `n + L` has the property if and only
  if `n` has it.

Differences from the paper:

- The paper argues with one-sided derivatives of `U_n`. The formalisation uses two inequalities
  that hold for every `C`: `U_n(C) ≥ U_n(k) + (C − k)·s` with `s` the right-hand slope at `k`, and
  the same at `k + 1` with the left-hand slope (`Un_ge_left`, `Un_ge_right`). It also uses the
  exact values of `U_n` at points just inside `[k, k+1]` (`exists_lt_left`, `exists_lt_right`).
  So no derivatives and no separate convexity lemma are needed.
- The periodicity is proved as in the paper, by shifting `k` by `2δt`, which moves both ends of
  `J_k` up by `L` (`inJ_shift`). It uses `n > 2 + b/2` only through `⌈(b+2)/2⌉ ≤ n`.

No statement of Theorem 6 was found to be false or imprecise. `CheckTheorem3.lean` compares the
criterion with a direct minimisation of `U_n` over its breaks, for eleven bets and `n < 60`.

#### Theorem 7, Proposition 12 and Lemma 22: the correction `κ_b` on a lattice

`Kappa.lean` (namespace `VonNeumann.Kappa`). With `D = (b+1)(b+4)`, `q(x, y) = x² + by²`, `d(P)²`
the least value of `q(P − z)` over `z ∈ ℤ²` (`isLeast_dsq`), the line
`ℓ_n : x + (b+2)y = n − 1/2` and its point `P_n`:

- `lattice_sum` (Lemma 22): `Σ_{k=1}^{N} 2(x − k + ½)⁺ = x² − dist(x, ℤ)²` for
  `−½ ≤ x ≤ N + ½`.
- `isLeast_Un_iff_line` (`b > 0` in any ordered field with floor, `n ≥ 1`): `v` is the least value
  of `U_n` on `[0, n]` if and only if `v − b(n−½)²/D` is the least value of
  `F_n(P) = q(P − P_n) − d(P)²` on `ℓ_n`.
- `minU_eq_kappa` (whole bet `b ≥ 1`, every `n ≥ 1`):
  `n(n−1)V(n) = bn(n−1)/D + κ_b(n mod L)`.
- `theorem4a`, `theorem4b`, `kappa_le`, `theorem4c`: Theorem 7(a)–(c); in particular
  `κ_b(r) ≤ b/(4D) − d(P_n)² ≤ −1/D` for `r ≢ 0, 1 (mod L)`, and `κ_b(r) = κ_b(r′)` when
  `r + r′ ≡ 1`.
- `isLeast_Mn`, `kappa_eq_Mn`: `M_n`, the least of the numbers `h_t` and `v_p`, exists and
  equals `−D·min F_n`, and `κ_b(r) = (b/4 − M_n)/D` for every `n ≥ 1` with `n ≡ r`.
- `prop2_even`, `prop2_odd` (Proposition 12): for even `b` some `h_t` is least; for odd `b` every
  `h_t` exceeds `M_n` exactly when `n mod L` is one of the `b − 1` remainders
  `(k+1)(b+3)/2 + kL/2` (`1 ≤ k ≤ b−1`), which are distinct (`Kappa.family_distinct`).

#### Proposition 5, Theorem 10 and Corollary 11: closed forms

`Closed.lean` (namespace `VonNeumann.Closed`).

- `prop_bound`, `kappa_le` (Proposition 5): the least value of `U_n` on `[0, n]` is at most
  `b(2n−1)²/(4D)`, and `κ_b(r) ≤ b/(4D)`.
- `closed_formula`, `valueSum_closed` (Theorem 10, `b > 0`, `n > 2 + b/2`): the least value of
  `U_n` on `[0, n]` is `(b(n−½)² − M_n)/D`; `closed_candidates` (every `n`, whole `b ≥ 1`): `M_n`
  is the least of `h_{t₁}, h_{t₁+1}, v_{p₁}, v_{p₁+1}` with `t₁ = ⌊(b+2)c/D⌋`, `p₁ = ⌊bc/D⌋`.
- `cor_kappa`, `cor_kappa_bound`, `cor_kappa_bound_L`, `cor_kappa_even_eq`, `cor_kappa_odd_eq`
  (Corollary 11): `κ_b(r) = (b/4 − M_n)/D`; for `r ≢ 0, 1`, `κ_b(r) ≤ −(b+1)/D`, and `≤ −2b/D` for
  even `b`; the bound is attained at `r = 2` for even `b` and at `r = (b+1)(b+3)/2` for odd `b`.

`KappaBridge.lean` shows that the two files define the same `h_t`, `v_p`, `M_n` and `κ_b`
(`kappa_eq_kappaB`).

Differences from the paper:

- The identity `n(n−1)V(n) = bn(n−1)/D + κ_b(n mod L)`, and with it Theorem 7(a) and the
  formula `κ_b(r) = (b/4 − M_n)/D`, hold for **every** `n ≥ 1`, not only for `n > 2 + b/2`
  (smallest instance: `b = 2`, `n = 2`, `κ = −2/9`, as at `n = 11`). The proof shows
  `U_n ≤ q − d²` on the line everywhere, with equality on `[0, 2n/(b+2)]`.
- Proposition 5 also holds for `n = 1`; the four candidates of Theorem 10 suffice for every `n`.
- Proposition 12 and Theorem 10 use a one-sided nearest-lattice-point argument at a minimiser
  instead of the concave function `G` of the paper; the bounds of Corollary 11 are checked for
  every `h_t` and `v_p` through integer formulas. The paper writes them as `−(b+1)/L` and `−b/L`;
  these agree with `−(b+1)/D` and `−2b/D`, since `L = D` for odd `b` and `L = D/2` for even `b`,
  and both forms are proved.

No statement was found to be false. `CheckKappa.lean` and `CheckClosed.lean` compare the line
formula, `M_n`, Theorem 7(b), (c), Proposition 12 and Theorem 10 with direct computation for
several bets over a full period.

#### Lemmas 23 and 24 and Theorem 9: the first player's best pure guarantee

`FirstGuarantee.lean`. `V1 n b` is `n(n−1)V₁(n)`, the most that a pure strategy of the first
player guarantees, defined as a maximum over subsets (`isGreatest_V1`).

- `exists_callTop_le`, `isLeast_guarantee`: against a pure strategy some reply that calls with
  the `k` highest cards is a best reply, so the guarantee of a pure strategy is its least payoff
  against these replies.
- `guarantee_block_eq` (Lemma 24, both signs of `σ = bt − (b+2)p`): the guarantee of the two-block
  strategy `(p, t)` in closed form (`blockGuarantee`), with `payoff_block_callTop` for its payoff
  against each reply.
- `exists_block_eq_V1`, `theorem6_blocks` (Lemma 23, and the first sentence of Theorem 9): some
  two-block strategy attains `V₁`, for every bet `b > 0` and every `n`.
- `theorem6_lower`: `n(n−1)V₁(n) ≥ (b/D)(c² − (c − sL)²)` for every integer `s` (whole `b ≥ 1`),
  so `≥ Λ_n`; `theorem6_eq`: equality at a nearest multiple of `L` under the paper's condition;
  `Un_le_mainTerm`: `κ_b ≤ 0`; `theorem6_worth`: the worth of randomisation for the first player
  and its bound `b(L²−1)/(4D)`.
- `KNGaps.VNFiniteWorth1.theorem6` (Theorem 9 as stated): over `ℝ`, the worth of randomisation
  read off the equilibria, as the payoff of every equilibrium minus `V₁`; the first statement for
  every real `b > 0`, with `V₁` the greatest guarantee of a pure strategy against every strategy;
  and, for a whole bet, the lower bound for every `n ≥ 2`, the equality under the paper's
  condition, the worth as a function of `n mod L` with its bound, and its symmetry under
  `r ↔ 1 − r` (`KNGaps.VNFiniteWorth1.worth1_symm`, `worth1_symm_eq`, `worthFormula_symm`).

Differences: `dist(c, Lℤ)` appears through a nearest multiple `s₀`; in the case `σ ≥ 1` the proof
needs only `c + e ≥ 0` where the paper writes `c + e ≥ 1`. No statement was found to be false.
`CheckFirstGuarantee.lean` compares `V1` (brute force over all pure strategies, `n ≤ 8`, nine
bets) with the best two-block guarantee, and `Λ_n` with `V1` for `b ≤ 5`, `n ≤ 29`.

#### Theorem 14 and Lemmas 25 and 26: the first player's best pure guarantee for large decks

`FirstPure.lean` (namespace `VonNeumann.FirstPure`), `FirstBridge.lean` and
`KNGaps/VNFiniteLine.lean`.

- `KNGaps.VNFiniteLine.lemma10` (Lemma 25): for every `τ` and every lattice point `z = (p, t)`,
  `D(q(P − z) − q(P − P_n)) = b(c − m)² + σ² − 2τσ` at the point `P = P_n + (τ/D)w` of the line
  (`linePt`); `b ≥ 0` suffices.
- `KNGaps.VNFiniteLine.lemma11_full` (Lemma 26): the guarantee of the two-block strategy
  `(p, t_p)` and the bound for every two-block strategy with `σ > 0`, the first part for every `p`
  (the paper assumes `p ≥ 1`), and the last sentence over `ℚ` for `n ≥ 1`; the earlier forms are
  `FirstPure.guarantee_eq_of_sigma_le` and `FirstPure.int_bound_sigma_nonneg` (the analysis by
  classes).
- `KNGaps.VNFiniteLine.theorem9` (Theorem 14 as stated): over `ℚ`, with `n(n−1)V` the least value
  of `U_n` on `[0, n]`, which is the value by Theorem 4. Its parts:
  - `FirstBridge.theorem9a` (Theorem 14(a), whole bet `b ≥ 1`): `n(n−1)V₁(n) = Λ_n` for every
    `n ≥ n*(b)`, and `n(n−1)V₁(n) > Λ_n` at `n*(b) − 1` when `n*(b) > 2`. Here `V₁` is the
    greatest guarantee of a pure strategy (`V1`, `isGreatest_V1`); `V1_eq_bestTwoBlock` connects
    it with the best two-block guarantee of `FirstPure.lean`.
  - `FirstPure.nStar_small`, `nStar_even_formula`, `nStar_odd_formula`: `n*(1) = n*(2) = 2`,
    `n*(3) = 99`, `n*(4) = 14`, `4n*(b) = b³ + 4b² − 4` for even `b ≥ 6`, and the formula for odd
    `b ≥ 5`.
  - `KNGaps.VNFiniteLine.theorem9b_V1` and `FirstPure.theorem9b` (Theorem 14(b), rational
    `b > 0`): `Λ_n` is at most the best guarantee for every `n ≥ 2`, with equality for `n` at
    least both of the paper's bounds.
  - `KNGaps.VNFiniteLine.theorem9c_whole` and `KNGaps.VNFiniteLine.theorem9c_rat` (Theorem 14(c),
    whole and rational bets): the worth `(b e₀² − M_n)/D`, with `n(n−1)V = (bc² − M_n)/D`, without
    the closed form of Theorem 10 as a hypothesis, which `FirstPure.theorem9c` takes.

Differences from the paper: the analysis by classes is done in integer coordinates, each class a
polynomial inequality in `b` with nonnegative coefficients after a shift; the small bets
(`b = 1` for `n ≤ 9`, `b = 2` for `n ≤ 6`, `b = 4` for `n = 14, …, 18`, since `N₋ ≈ 18.7 > n*(4)`)
are settled by kernel evaluation (`decide +kernel`), so nothing is left to the program of the
paper's appendix. No statement was found to be false. `CheckFirstPure.lean` compares Lemma 24
with brute force and evaluates `n*(b)` for `b ≤ 12` (2, 2, 99, 14, 461, 89, 1366, 191, 3317,
349, 6572, 575).

#### Theorems 8 and 13: what randomisation is worth to the second player

`SecondPure.lean` and `KNGaps/VNFiniteSecond2.lean`. Here `V` is the least value of `U_n` on
`[0, n]`, `W` the least of `U_n(0), …, U_n(n)`, and the worth of randomisation is `W − V`; the
statements of `SecondPure.lean` take these values as `IsLeast` hypotheses.

- `theorem5_pure`, `isLeast_pureValues_iff` (Theorem 8, first statement; `b > 0` in any ordered
  field, `n ≥ 1`): the least value of `bestReply` over the second player's pure strategies exists
  and equals `W`.
- `worth2_mono` (whole bet `B ≥ 1`): the worth at `n + L` is at least the worth at `n`, for every
  `n`.
- `worth2_shift_eq`, `worth2_periodic`, `worth2_symm`: the worth is the same at `n` and `n + jL`,
  and at `n` and `n′` with `n + n′ = jL + 1`, whenever `(B+2)² ≤ 2n`; `worth2_shift_eq_note`,
  `worth2_mod`, `worth2_symm_note` give the same under the paper's bound
  `n ≥ 3(b+1)(b+2)(b+4)/(4b)`, which implies `(B+2)² ≤ 2n`.
- `theorem8` (`FloorRing`, `b > 0`, `n ≥ 2`): `W = min(bc²/D + μ₂(n), b⌊C₀²/4⌋)`, with Lemma 22
  as `lattice_sum` and `μ₂` the least value of `g_n` over the integers (`mu2_le`).
- `KNGaps.VNFiniteSecond2.theorem8_full` (Theorem 13 as stated): over `ℝ`, `n(n−1)V₂(n)` for
  every real `b > 0` and `n ≥ 2`; the worth for `n > 2 + b/2` with `M_n`
  (`KNGaps.VNFiniteSecond2.worth2_closed`); for a whole bet the formula for `μ₂` by distances to
  `2ℤ + 1` and `2ℤ` (`KNGaps.VNFiniteSecond2.mu2_whole`), the periodicity of `μ₂(n) + M_n/D`
  (`KNGaps.VNFiniteSecond2.mu2_add_M_mod`) and the criterion for the worth to equal it
  (`KNGaps.VNFiniteSecond2.worth2_eq_iff`).

Differences from the paper: monotonicity is proved for every `n`, not only `n > 2 + b/2`; the
periodicity and symmetry need only `(B+2)² ≤ 2n`, weaker than the paper's bound; in Theorem 13
the lower bound is shown whole number by whole number instead of by the case split on where
`g_n` is least. No statement was found to be false. `CheckSecondPure.lean` compares Theorem 8
with brute force over all pure strategies (`n ≤ 9`) and Theorem 13 with the least of
`U_n(0), …, U_n(n)` (`n ≤ 60`) for nine bets.

#### Theorems 15 and 16 and Lemma 27: every real bet

These results are in `KuhnLean/VNGeneral/` (namespace `VNGeneral.<File>`).

- `Strip.strip`, `Strip.strip_strategies` (Theorem 15, every real `b > 0` and every `n ≥ 2`):
  `n(n−1)V₁(n)` is the larger of 0 and the greatest `E(p, t)` over the whole numbers with
  `p, t ≥ 1`, `p + t ≤ n` and `−(b+2) ≤ σ ≤ b`, and the best strategies without randomisation.
- `StripCommon.lemQ_c` (Lemma 27(c)); (a) is `StripCommon.Q_of_nonneg` and `Q_of_nonpos`, and
  (b) is `Q_lower` and `Q_upper`.
- Theorem 16: (a) `WorthAB.worth_a`, (b) `WorthAB.worth_b`, (c) `WorthD.worth_c` and
  `WorthC.worth_c_rat`, (d) `WorthD.worth_d_density` and `WorthD.worth_d_infinite`, (e)
  `WorthE.worth_e` and `BadlyApprox.worth_e_pq_uncond`, for bets whose `2/b` has bounded partial
  quotients, through `BadlyApprox.boundedPQ_badlyApprox` (bounded partial quotients make a number
  badly approximable, proved from Legendre's theorem in Mathlib).

### What to read

To trust the results you need to read only the definitions and the statements:

- [`KuhnLean/VonNeumann/Defs.lean`](KuhnLean/VonNeumann/Defs.lean): the game (`dealPayoff`,
  `payoff`), strategies, `IsEquilibrium`, `HasPureEquilibrium`, and the conditions
  `Theorem1bCondition` and `Theorem1bConditionRat`.
- The statements of `theorem1b`, `theorem1b_rat` and `theorem1b_irrational`.
- In [`KuhnLean/VonNeumann/Value.lean`](KuhnLean/VonNeumann/Value.lean): the definitions
  `bestReply`, `gammaC`, `Un`, `IsBreak`, `bestReplyValues`, `mainTerm` and `kappaPeriod`, and
  the statements listed under Theorem 4 above.
- In [`KuhnLean/VonNeumann/OptimalPure.lean`](KuhnLean/VonNeumann/OptimalPure.lean): the
  definitions `IsOptimal` and `HasOptimalPure`, and the statements listed under Theorem 2(a)
  and (c) above. `block n p t` (in `Shape.lean`) is the strategy that bets with the cards
  `1, …, p` and `n−t+1, …, n`.
- In [`KuhnLean/VonNeumann/Theorem3.lean`](KuhnLean/VonNeumann/Theorem3.lean): the definitions
  `IsOptimal2`, `HasOptimalPure2`, `halfUp`, `cntA` and `cntB`, and the statements listed under
  Theorem 6 above.
- The statements of the declarations of the table in `KuhnLean/KNGaps/VNFinite*.lean`, which
  restate the results as the paper states them.

The other files are the proof, which Lean checks:

| File | Contents |
|---|---|
| `Comparisons.lean` | Lemma 1 as finite-sum identities; pure equilibria ⇔ conditions (E1), (E2) |
| `Shape.lean` | Increments of Δ and z, monotonicity of z, the shape of equilibria (Lemma 17) |
| `Equilibria.lean` | Lemmas 18 and 19; `hasPureEquilibrium_iff` |
| `Theorem1b.lean` | The gcd argument and the windows; `theorem1b`, `theorem1b_rat` |
| `IrrationalBet.lean` | `theorem1b_irrational` |
| `Value.lean` | Lemmas 20 and 21, Theorem 4, minimax via Sion, the shift identity, `κ`, Corollary 3 |
| `OptimalPure.lean` | Lemma 19(c) with a randomising reply; Theorem 2(a), 2(c) and Corollary 3 |
| `Theorem3.lean` | Theorem 6: whole minimisers, the criterion by slopes and by intervals, periodicity |
| `Kappa.lean` | Theorem 7 and Proposition 12: `κ_b` and `M_n` on the lattice |
| `Closed.lean` | Proposition 5, Theorem 10, Corollary 11 |
| `KappaBridge.lean` | The two definitions of `κ_b` and `M_n` agree |
| `FirstGuarantee.lean` | Lemmas 23, 24, Theorem 9 |
| `FirstPure.lean`, `FirstBridge.lean` | Lemma 26, Theorem 14 |
| `SecondPure.lean` | Theorem 8, Lemma 22, Theorem 13 without `M_n` |
| `KNGaps/VNFiniteLemmas.lean` | Lemmas 1, 17, 18, 19, 21 and Theorem 6 as stated |
| `KNGaps/VNFiniteLine.lean` | Theorem 4 as stated, Lemmas 25, 26, Theorem 14 |
| `KNGaps/VNFiniteWorth1.lean` | Theorem 9 as stated |
| `KNGaps/VNFiniteSecond2.lean` | Theorem 13 as stated |
| `VNGeneral/Strip.lean`, `StripCommon.lean` | Theorem 15, Lemma 27 |
| `VNGeneral/WorthAB.lean`, `WorthC.lean`, `WorthD.lean`, `WorthE.lean`, `BadlyApprox.lean` | Theorem 16 |
| `Check.lean` | Brute-force check of Theorem 2(b) for small `n` (not part of the build) |
| `CheckValue.lean` | Brute-force check of the Theorem 4 statements (not part of the build) |
| `CheckOptimal.lean` | Brute-force check of Theorem 2(a), 2(c) and Corollary 3 (not part of the build) |
| `CheckTheorem3.lean` | Check of the criterion of Theorem 6 against `U_n` (not part of the build) |
| `CheckKappa.lean`, `CheckClosed.lean` | Checks of Theorems 7, 10, Proposition 12 (not part of the build) |
| `CheckFirstGuarantee.lean` | Checks of Lemmas 23, 24 and Theorem 9 (not part of the build) |
| `CheckFirstPure.lean` | Checks of Lemma 24 and `n*(b)` (not part of the build) |
| `CheckSecondPure.lean` | Checks of Theorems 8 and 13 (not part of the build) |

## Part B: von Neumann poker with arbitrary hand distributions, suits, several bets and a raise

*Von Neumann poker with arbitrary hand distributions, suits, several bets and a raise.* The
declarations are in `KuhnLean/VNGeneral/` (namespace `VNGeneral.<File>`).

### The game

Each player antes one chip and receives a hand. The first player checks (the higher hand wins
the antes) or bets `b > 0` chips; after a bet the second player folds (the first player wins the
second player's ante) or calls (the higher hand wins `1 + b`). Equal hands tie. The hands are
independent real random variables with arbitrary distributions `F` and `G`, atoms allowed
(`Laws`, `LawsThm`, `LawsCor`, `Bets`, `BetsA`, `BetsB*`); two cards of a deck in which several
cards may have the same rank, dealt with or without replacement (`Decks`, `Suits`, `SuitsSuff`,
`Windows`); or the cards `1, …, n`, dealt without replacement (`BetsDeck*`, `BetsValue*`,
`Raise`, `RaiseCor`). With several bets the first player checks or bets one of
`b_1 < ⋯ < b_k`, and the second player has a calling probability for each bet. In the game with
a raise the second player may also raise a bet of `B` by `R` chips, after which the first player
folds or calls. Strategies on a continuum of hands are measurable functions with values in
`[0, 1]`, and optimality is stated by certificates: a strategy that guarantees `V` and one that
concedes at most `V`. No minimax theorem is used.

### The results

Every theorem, lemma and corollary of the paper, 12 results in all, is marked with a declaration;
the remarks are not numbered. Names in the notes are in `VNGeneral` and are relative to the file
of the declaration where no file is given.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Lemma 1 | `lem:comparisons` | `VNGeneral.Laws.comparisons_c` | (c); (a) `Laws.comparisons_a`, (b) `Laws.comparisons_b`, and that `z_β` does not increase, `Laws.antitone_z` |
| Theorem 2 | `thm:laws` | `VNGeneral.LawsThm.laws_a` | (a), the value as a certificate; (b), (c), (d) `LawsThm.laws_b`, `laws_c`, `laws_d` |
| Corollary 3 | `cor:continuous` | `VNGeneral.LawsCor.cor_equilibrium` | the equilibrium in pure strategies; the formula for `U` `LawsCor.U_eq_Ucor`, the criterion for minimisers `cor_minimiser_iff`, the calling hands `cor_calls`, the root of (1) `cor_root`, and `F = G` `cor_vonNeumann`, `cor_vonNeumann_value` |
| Theorem 4 | `thm:decks` | `VNGeneral.Decks.thm_decks` | the value as a certificate; the remark after it, that one card of each rank gives the function `U_n` of Part A, is `Decks.U_ones_eq_Un` |
| Theorem 5 | `thm:suits` | `VNGeneral.SuitsSuff.thm_suits` | (a) and (b); sufficiency `SuitsSuff.suff_i`, `suff_ii`; necessity `Suits.necessity`; (c) `Suits.part_c`; condition (ii) as stated, with `p_s` and `t_s`, `SuitsSuff.condII_iff_rat`; the example after it, `n = m = 3` and `b = 1/3`, `Suits.counterexample` |
| Corollary 6 | `cor:windows` | `VNGeneral.Windows.cor_windows` | the second statement (`m ≥ (b+2)/2`) `Windows.cor_windows_range`; the periodicity in the remark after it `Windows.periodicity` |
| Theorem 7 | `thm:bets` | `VNGeneral.BetsValueFull.thm_bets_full` | all parts in one statement, with no hypothesis beyond the paper's; see below |
| Theorem 8 | `thm:raise` | `VNGeneral.Raise.thm_raise` | the total `Raise.total_eq`, `thm_raise_total`; the order of `a, …, f` and the equations (2) before it `Raise.ffg_claims`; `n ≥ 2` is not needed |
| Corollary 9 | `cor:raise` | `VNGeneral.RaiseCor.cor_raise_a_rat` | (a) with the hypothesis `ν > 0`; (b) `RaiseCor.cor_raise_b`, `cor_raise_b_converse`; the examples after it `example_2_6_sizes`, `example_1_2_sizes` |
| Lemma 10 | `lem:threshold` | `VNGeneral.Laws.threshold` | |
| Lemma 11 | `lem:phi` | `VNGeneral.Laws.phi` | |
| Lemma 12 | `lem:blockers` | `VNGeneral.Suits.isEquilibrium_iff` | (b); (a) `Suits.betGain_ind`, `callGain_ind`; (c) `Suits.Eq_succ`, `Dq_succ` |

Of the tables only Table 4 is verified, every row (`BetsDeckExamples.table_rows`, by evaluation in
the kernel). The other tables and the computations of the section comparing the results with
exact computations rest on the programs of the paper's appendices.

#### Theorem 7: several bet sizes

`BetsValueFull.thm_bets_full` is one declaration: the conjunction of (a), (b), the statements on
`K`, and (c), each closed under its quantifiers.

- (a), independent hands with `Pr(X = Y) = 0`: a minimiser of `Ũ` exists (`Bets.exists_min_Ut`),
  and `BetsA.thm_bets_a_uncond` and `BetsA.thm_bets_a_value_uncond` give the value and the optimal
  strategies `γ^{λ*}`. The first player's optimal strategy is explicit, so that the minimax theorem
  of Sion is not needed.
- (b), hands without atoms: `BetsB.thm_bets_b`, which contains the equation for `λ*`
  (`BetsB.minimiser_root`), and `BetsBPure.thm_bets_b_value`; for `F = G`,
  `BetsBEqual.thm_bets_b_equal` and `BetsBPure.thm_bets_b_equal_value` (`V = K/(1+K)` and
  `λ* = 2/(1+K)`). `BetsValueFull.ties_of_atomless` shows that the condition `Pr(X = Y) = 0`,
  which (b) takes over from (a), follows from the condition that `G` has no atoms.
- The statements on `K`, in `BetsCommon`: the identity
  `1/6 − K = (4/3)(c_k³ + ∑_i (c_{i−1} − c_i)³)` (`sixth_sub_Ksum`), `K < 1/6`
  (`Ksum_lt_sixth`), `K` as a function of the list of bets (`Ksum_eq_KofList`), `K` increases
  when a bet is added (`KofList_lt_ins`), and `K → 1/6`, so that the value tends to `1/7`
  (`KofList_tendsto`).
- (c), the deck of the cards `1, …, n`: the sum has a minimiser on `[0, (b_1+2)n]`
  (`BetsDeck.exists_min_Udeck`), and `BetsValue.deck_value_uncond` states the value as a
  certificate with explicit optimal strategies, `BetsValue.betaOpt` for the first player and
  `γ^{λ*}` (`BetsDeck.gammaLam`) for the second; the two form an equilibrium, and a number `V` is
  the value per deal if and only if `n(n−1)V` is the least value of the sum. It uses no minimax
  theorem and no hypothesis beyond the paper's. The supporting results are
  `BetsValueHinge.Udeck_eq` (the sum as a sum of hinges), `BetsValueHinge.slopes_of_min` (the
  one-sided slopes at a minimiser) and `BetsValue.guarantee` (what `betaOpt` guarantees). For
  rational bets the least `N` exists (`BetsValueFull.exists_least_wholeAt`). The equilibria in
  pure strategies for every positive multiple `ν` of `N` and `n ∈ {ν, ν + 1}` are
  `BetsDeck.deck_pure_multiple`, for every arrangement of the bluffs as in the theorem, and such
  an arrangement exists by `BetsDeck.exists_arrangement`.
- Table 4 (`K`, `V` and `N` for some sets of bets): `BetsDeckExamples.table_rows`; the bets 1
  and 2, with `N = 41`, are `BetsDeckExamples.deck_b12`.

### Differences from the paper

No statement was found false. The following are imprecisions or places where the proof differs.

- Corollary 9(a) needs `ν > 0`: for `ν = 0` the decks of 0 and 1 cards have no deals. The
  condition `n ≥ 2` in Theorem 8 is not used.
- Theorem 7(b) keeps the condition `Pr(X = Y) = 0` of (a), as the paper does, although it follows
  from the condition that `G` has no atoms (`ties_of_atomless`).
- Theorem 7(c): for a general deck size the paper describes an optimal strategy of the second
  player only; `betaOpt`, which may randomise, is an optimal strategy of the first. The paper
  takes for granted that the least `N` exists for rational bets; `exists_least_wholeAt` proves
  it.
- The proof of Lemma 11 identifies a best reply with a strategy `γ_C`, which is not needed.
- Corollary 6: the remark after it that `vL` is the least whole multiple of `L` is not
  formalised; only that `vL` is a whole multiple of `L` is used.
- Theorem 8: `Raise.ffg_claims` verifies the order of `a, …, f` and the equations (2) that the
  paper states before the theorem. That these cut points solve the continuous game is cited from
  the literature and not formalised.

### What to read

`KuhnLean/VNGeneral/Laws.lean` (the game with independent hands, Lemmas 1, 10 and 11),
`LawsThm.lean` and `LawsCor.lean` (Theorem 2 and Corollary 3), `Decks.lean` (Theorem 4),
`Suits.lean`, `SuitsSuff.lean` and `Windows.lean` (Theorem 5, Lemma 12 and Corollary 6),
`Bets.lean`, `BetsA.lean`, `BetsB.lean`, `BetsBPure.lean`, `BetsBEqual.lean`, `BetsPit.lean` and
`BetsCommon.lean` (Theorem 7(a), (b) and the statements on `K`), `BetsDeck.lean`,
`BetsValueHinge.lean`, `BetsValue.lean` and `BetsDeckExamples.lean` (Theorem 7(c) and Table 4),
`BetsValueFull.lean` (Theorem 7 in one statement), and `Raise.lean` and `RaiseCor.lean`
(Theorem 8 and Corollary 9).

## Part C: von Neumann poker with dependent hands

*Von Neumann poker with dependent hands: shares of a total and Farlie–Gumbel–Morgenstern
densities.* The declarations are in `KuhnLean/VNGeneral/` (namespace `VNGeneral.<File>`).

### The game

The betting is that of Part B with one bet `b > 0`. The hands `(X, Y)` have a joint density on
the unit square, so that ties have probability zero: the shares `X = X_1`, `Y = X_2` of a total
of 1 divided uniformly at random among `N` shares (`SharesGame`, `Shares`, `SharesThree`), with
`Y = 1 − X` for `N = 2`, or the Farlie–Gumbel–Morgenstern density
`h(x, y) = 1 + θ(1 − 2x)(1 − 2y)` with `−1 ≤ θ < 0` (`FgmNeg*`) or `0 < θ ≤ 1` (`FgmPos*`),
on the setting of `FgmDefs`. Strategies are measurable functions with values in `[0, 1]`. A value
is stated as a certificate; no minimax theorem is used.

### The results

Every theorem, lemma and proposition of the paper, 7 results in all, is marked with a
declaration. Names in the notes are in `VNGeneral` and are relative to the file of the
declaration where no file is given.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Lemma 1 | `lem:comparisons` | `VNGeneral.DepLem1.lemma1` | (a) to (d) in one statement, for every joint density on the square, bounded or not (`DepLem1.IsJointDensity`); see below |
| Proposition 2 | `prop:shares` | `VNGeneral.Shares.prop_shares` | `N ≥ 3`; `N = 2` (`Y = 1 − X`) is `Shares.shares_two`; also `Shares.shares_zero`, `shares_pos`; the value as a certificate |
| Theorem 3 | `thm:three` | `VNGeneral.SharesThree.thm_three` | `0 < b < 2`; the remarks after it: `b = 1` `SharesThree.b_one`, the best bet `SharesThree.best_bet` and `Shares.three_best_bet` |
| Theorem 4 | `thm:fgm` | `VNGeneral.FgmNeg.fgm_c` | (c), with the uniqueness almost everywhere and the value as a certificate; (a) `FgmNegCubic.fgm_a`, (b) `FgmNegZeta.fgm_b`, (d) `FgmNegD.fgm_d_lowest`, `fgm_d_near_zero`; the cut points of the row `θ = −1`, `b = 1` of Table 1 `FgmNegSample.fgm_sample` |
| Theorem 5 | `thm:fgmpos` | `VNGeneral.FgmPosEq.thm_fgmpos_b_exists` | (b), existence, and (d), the value, with `FgmPosEq.W_star_eq`; (a) `FgmPosExist.thm_fgmpos_a_uncond`; uniqueness in (b) `FgmPos.thm_fgmpos_b_unique`; (c) `FgmPos.thm_fgmpos_c`; (e) `FgmPos.thm_fgmpos_e` |
| Lemma 6 | `lem:fgm-reply` | `VNGeneral.FgmNegReply.fgm_reply` | `−1 ≤ θ < 0`, the standing assumption of the proof of Theorem 4 |
| Lemma 7 | `lem:fgm-flat` | `VNGeneral.DepLem7.lemma7_a` | (a); (b) `DepLem7.lemma7_b`; every interval `J`; `θ > 0` and `b > 0` |

Of the tables only the cut points of the row `θ = −1`, `b = 1` of Table 1 are verified; the other
entries and the programs of the appendices are not part of the verification.

#### Lemma 1 and the equilibrium condition

- `DepLem1.lemma1`: (a) to (d) for every joint density `f` on the square (`IsJointDensity`:
  measurable, non-negative on the square, integrable, total mass 1), bounded or not. `Δ_γ` and
  `z_β` are computed from the conditional densities given `X = x` and `Y = y` (0 where the marginal
  density is 0); `DepLem1.lemma1_a_condExp` and `lemma1_b_condExp` show that they are versions of
  the conditional expectations of the paper.
- The parts separately: `lemma1_a` and `lemma1_b` (as changes of the expected winnings),
  `lemma1_a_cond` and `lemma1_b_cond` (for a single hand where the marginal density is positive),
  `lemma1_c` and `lemma1_c_marginal` (as integrals against the marginal laws), and `lemma1_d`
  (almost everywhere for the laws of `X` and `Y`).
- `DepLem1Fgm` ties Lemma 1 to the files on the Farlie–Gumbel–Morgenstern density:
  `isJointDensity_h`, `Delta_h`, `zeta_h`, `isEquilibrium_h_iff` and `fgm_lemma1_d`.

#### Shares of a total

- `Shares.prop_shares` (Proposition 2, `N ≥ 3`): the value is zero if and only if
  `b ≥ 2^{N−1} − 2`, with the equilibrium in pure strategies of the proposition. For
  `b < 2^{N−1} − 2` the first player has a strategy that guarantees a positive amount, which
  replaces the minimax theorem. `Shares.shares_two` is the case `N = 2`, in which `Y = 1 − X`.
- `SharesThree.thm_three` (Theorem 3): the cut points `a < d < κ < 1/2`, the equilibrium in pure
  strategies and the value `b(2 − b)²/(12 + 20b − b²)`. `SharesThree.b_one` is the case `b = 1`
  (the cut points `2/31`, `11/31`, `14/31` and the value `1/31`); `SharesThree.best_bet` and
  `Shares.three_best_bet` enclose the best bet, `0.45281402 < b < 0.45281403`, and its value,
  `0.051984 < V < 0.051985`, by exact rational arithmetic.

#### The Farlie–Gumbel–Morgenstern density

- Negative dependence, `−1 ≤ θ < 0` (Theorem 4 and Lemma 6): `FgmNegReply.fgm_reply` (the best
  reply of the second player through the linear function `ℓ`), `FgmNegCubic.fgm_a`,
  `FgmNegZeta.fgm_b`, `FgmNeg.fgm_c` (the unique equilibrium, up to sets of hands of probability
  zero, and the value), `FgmNegD.fgm_d_lowest` and `fgm_d_near_zero`. `FgmNegSample.fgm_sample`
  encloses the cut points of the row `θ = −1`, `b = 1` of Table 1 to the four decimals shown.
- Positive dependence, `0 < θ ≤ 1` (Theorem 5 and Lemma 7): `FgmPosExist.thm_fgmpos_a_uncond`
  (the solution of the equations of (a)), `FgmPosEq.thm_fgmpos_b_exists` (the equilibrium and its
  value), `FgmPos.thm_fgmpos_b_unique`, `thm_fgmpos_c` and `thm_fgmpos_e`.
  `DepLem7.lemma7_a` and `lemma7_b` state Lemma 7 for every interval of hands: `J` order-connected
  in `[0, 1]`, open, half-open or closed, empty intervals and single points included; the forms
  for the four kinds of interval are `lemma7_a_Ioo`, `lemma7_a_Ico`, `lemma7_a_Ioc`,
  `lemma7_a_Icc` and `lemma7_b_Ioo`, `lemma7_b_Ico`, `lemma7_b_Ioc`, `lemma7_b_Icc`. The paper's
  `λ` and `μ` are `l` and `m`. The earlier forms, for closed intervals
  `[p, q]`, are `FgmPosFlat.lem_fgm_flat_a` and `lem_fgm_flat_b`.

### Differences from the paper

No statement was found false. The following are imprecisions or places where the proof differs.

- Lemma 1 holds for every joint density on the square, bounded or not; neither `b > 0` nor the
  total mass 1 is needed.
- Theorem 4(a) concerns the hands in `(0, d)`, as the paper states: the hand 0, of probability
  zero, also bets when `a₀ = 0`. The polynomials are named: `κ` is a root of `q`, and if `I(d)` is
  not empty, `a` is a root of `p` and `a₀` is 0 or a root of `p`.
- In Theorem 5(a) the existence of a solution is proved without the theorem of Poincaré and
  Miranda: the first equation determines `m₁` as a continuous function of `m₂`, and the
  intermediate value theorem, applied twice, gives a solution of the second.
- Lemma 7 is proved for `θ > 0`; the paper has `0 < θ ≤ 1`, the standing assumption of
  Theorem 5.
- Of the tables only the cut points of the row `θ = −1`, `b = 1` of Table 1 are verified.

### What to read

`KuhnLean/VNGeneral/DepLem1.lean` (the game with a joint density and Lemma 1),
`SharesGame.lean`, `Shares.lean` and `SharesThree.lean` (Proposition 2 and Theorem 3),
`FgmDefs.lean` (the Farlie–Gumbel–Morgenstern density), `DepLem1Fgm.lean`, `FgmNegReply.lean`,
`FgmNegCubic.lean`, `FgmNegZeta.lean`, `FgmNeg.lean`, `FgmNegD.lean` and `FgmNegSample.lean`
(Theorem 4 and Lemma 6), and `DepLem7.lean`, `FgmPosFlat.lean`, `FgmPosBasic.lean`,
`FgmPosExist.lean`, `FgmPos.lean` and `FgmPosEq.lean` (Theorem 5 and Lemma 7).

## Part D: Newman's poker with `n` cards and the bets `1, …, b`

*Newman's poker with finitely many cards, and a three-player model.* The declarations are in
`KuhnLean/Newman/` (namespace `Newman`) and in the files `Newman*.lean` of `KuhnLean/KNGaps/`
(namespace `KNGaps.<File>`).

### The game

Each player antes one chip and receives one of the cards `1, …, n`; all `n(n−1)` ordered deals
count. The first player checks (the higher card wins the antes) or bets `s` chips, `1 ≤ s ≤ b`.
After a bet the second player folds (the first player wins the second player's ante) or calls
(the higher card wins `1 + s`). A strategy of the first player (`IsStrat1`) gives, for each card,
a probability of each option `0, …, b` (`0` = check); one of the second player (`IsStrat2`) gives,
for each bet and card, a probability of calling. `payoff n b σ γ` is the first player's winnings
summed over the deals. `IsEquilibrium` asks each strategy to be a best reply to the other against
all mixed deviations, and `HasPureEquilibrium n b` asks for such a pair of pure strategies.

`u b = 1/(10/9 + 4∑_{s<b} 1/((s+2)²(s+3)²))`, and `aC`, `cC`, `tC`, `vC`, `βC` are the numbers
`a = 1 − u_b`, `c`, `t_s`, `v_s`, `β_s` of Theorem 2. `Nb b` is the least common multiple of the
denominators of `a`, `c`, `t_s`, `v_s`, `β_s` (`1 ≤ s ≤ b`); `Nb_isLeast` shows that it is the
least positive whole number `N` such that `N` times each of them is a whole number, the definition
in Theorem 5. It evaluates to 41, 517, 519, 25481, 204073 for `b = 2, …, 6`.

### The results

Every theorem and lemma of the paper, 13 results in all, is marked with a declaration. A value is
stated as a certificate: strategies of the two players such that the first gains at least the
value against every strategy of the second and the second concedes at most the value against every
strategy of the first. No minimax theorem is used. Strategies in the continuous models are
measurable.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Theorem 1 | `thm:value` | `KNGaps.NewmanValue.thm_value` | every `n`; the value as a certificate at a minimiser of `W_{n,b}` |
| Theorem 2 | `thm:cont` | `KNGaps.NewmanContAny.thm_cont_sets` | every arrangement of the bluffs, mixed ones by `KNGaps.NewmanContAny.thm_cont_any'`; for `b = ∞`, the first player's strategies have a finite expected bet at each hand, which the paper does not state |
| Theorem 3 | `thm:limits` | `KNGaps.NewmanValueLimits.thm_limits_a` | (a); (b) `thm_limits_b`, (c) `thm_limits_c`; `V(n, ∞)` is the value of the game with unlimited bets in which each strategy of the first player uses finitely many bet sizes, which the paper does not specify |
| Theorem 4 | `thm:period` | `KNGaps.NewmanValuePeriod.thm_period_value` | `b = 2, 3, 4`: `KNGaps.NewmanValuePeriod.thm_period_small_value`, by evaluation in the kernel over one period |
| Theorem 5 | `thm:pure` | `Newman.thm5a` | (b) `Newman.thm5b`, with any arrangement of the bluffs, and the value `KNGaps.NewmanValueReply.thm_pure_b_value`; (c) `Newman.thm5c` |
| Lemma 6 | `lem:threshold` | `KNGaps.NewmanValueLemmas.D_gamC_le` | every strategy of the second player |
| Lemma 7 | `lem:gain` | `KNGaps.NewmanValueLemmas.D_gamC` | `0 ≤ C_s ≤ n`, as for every strategy |
| Lemma 8 | `lem:reply` | `KNGaps.NewmanValueReply.lem_reply` | `C_s ≤ n`, which the paper takes for granted |
| Lemma 9 | `lem:full` | `KNGaps.NewmanValueReply.lem_full` | `m = 0` allowed |
| Lemma 10 | `lem:reduce` | `KNGaps.NewmanValueReply.lem_reduce` | |
| Lemma 11 | `lem:structure` | `KNGaps.NewmanValueReply.lem_structure` | `m ≥ 4`, which includes the paper's `m ≥ 6`; (ii) in a stronger form |
| Lemma 12 | `lem:cases` | `KNGaps.NewmanValueReply.lem_cases` | `m ≥ 4`; the paper's case split |
| Theorem 13 | `thm:three` | `KNGaps.NewmanThree.thm_three` | expected payoffs as iterated integrals; ties, of probability zero, count as losses |

Table 3, of the three-player model, is verified in Part E (`VNOpen.Three.table_three`). The other
tables, the best bet `b*` of the three-player model and the searches of the section on open problems
rest on the programs of the paper's appendices and are not verified.

#### Theorem 1 and Lemmas 6 and 7: the value

`Wn n b m = Σ_{k<n} max{0, 2k − m, max_{1≤s≤b} (s m/(s+2) − s(2k+1))}`; the inner maximum together
with `0` is written `(Icc 1 b).fold max 0 (valT m · k)`. `BR n b γ` is the most the first player
can win against `γ`, summed over the deals, and `brValues n b` is the set of its values over the
strategies of the second player. `gamM n m` calls each bet `s` with the `m/(s+2)` highest cards, the
highest of the remaining cards with probability equal to the fractional part.

- `BR_gamM`: against `gamM n m`, `0 ≤ m ≤ 3n`, the most the first player can win is `W_{n,b}(m)`.
- `exists_le_BR`: against any strategy the first player can win at least `W_{n,b}(m)` for some
  `m ∈ [0, 3n]` (with `m = min_s (s+2)C_s`).
- `thm1` (upper-value form, `b ≥ 1`): the least value of `BR` over the second player's strategies
  exists and equals the least value of `W_{n,b}` on `[0, 3n]`; `gamM n m` attains it at every
  minimiser `m`. `isLeast_brValues_iff` states the equality of the two least values on its own.
- `KNGaps.NewmanValue.thm_value` (Theorem 1 as stated, `b ≥ 1`, every `n`): at a minimiser `m₀`
  of `W_{n,b}` on `[0, 3n]`, the strategy `sigOpt n b m₀` of the first player guarantees
  `W_{n,b}(m₀)` against every strategy of the second player, `gamM n m` concedes at most that at
  every minimiser `m`, and the pair is an equilibrium. `KNGaps.NewmanValue.isTotalValue_iff`: the
  total value is the least value of `W_{n,b}`; `KNGaps.NewmanValue.optimal2_iff`: the optimal
  strategies of the second player are those whose best reply attains it;
  `KNGaps.NewmanValuePeriod.Vval_isValue`: the value `V(n, b)` per deal.
- `Wn_eq_hinge`, `thm1_convex`: `W_{n,b}` is a finite sum of hinge functions `w·max(e(m − p), 0)`
  with `w ≥ 0`, so it is piecewise linear and convex. The hinges of a card `k` are `2k` (the
  bluff) and `(2k+1)q_s` with `q_1 = 3` and `q_s = (s+1)(s+2)/2` (`fold_hinge`).
- `best_bet`: in the inner maximum the best bet is the largest `s ≤ b` with
  `(s+1)(s+2)(2k+1) < 2m`, or `s = 1` if there is none.
- `KNGaps.NewmanValueLemmas.D_gamC_le` (Lemma 6), for every strategy `γ` of the second player and
  `γ_C` (`gamC`), with `KNGaps.NewmanValueLemmas.isGreatest_payoff` (the second statement) and
  `KNGaps.NewmanValueLemmas.gamC_pure` (the third); `KNGaps.NewmanValueLemmas.D_gamC` (Lemma 7),
  for every `0 ≤ C_s ≤ n`. `D_thr_le` and `D_thr` are the forms for pure strategies of the second
  player that the proof of Theorem 5 uses.

#### Theorem 3: the limits

- `thm3a_upper`, `thm3a_upper_least` (Theorem 3(a), upper bound, `n, b ≥ 1`): the second player
  can hold the first to `V_b(2n−1)²/4 ≤ n²V_b + b(b+3)/8`, summed over the deals, where
  `V_b = aC b = 1 − u_b`. The strategy is `gamM n m` at `m = u_b(2n−1)`.
- `KNGaps.NewmanLimits.thm3a_lower`, `KNGaps.NewmanLimits.thm3a` (Theorem 3(a)): the paper's
  binned strategy guarantees `n²V_b − (b+1)n` against every strategy of the second player, so
  both bounds of (a) hold.
- `thm3b` (Theorem 3(b)): if `(b+1)(b+2) ≥ 6n`, the least value of `BR` is the same for every bet
  limit `b' ≥ b`; `Wn_sat` gives `W_{n,b'} = W_{n,b}` on `[0, 3n]`.
- `KNGaps.NewmanLimitsC.thm3c_upper`, `KNGaps.NewmanLimitsC.thm3c_lower` (Theorem 3(c)): the
  second player can hold the first to `V_∞(n(n−1) + 1/4)`, at most
  `n(n−1)(V_∞ + (3 + ln n)/(n−1))`, for every bet limit; for the bet limits with
  `(b+1)(b+2) ≥ 6n` the first player can guarantee `n(n−1)(V_∞ − 6n^{−3/4})`.
- `KNGaps.NewmanValueLimits.thm_limits_a`, `thm_limits_b`, `thm_limits_c` (Theorem 3 as stated):
  the three parts for the value, with the sharper upper bound in (a); `tendsto_VnInf`:
  `V(n, ∞) → V_∞`; `VInf_eq_cont`: `V_∞` is the value `1 − u_∞` of the continuous game with
  unlimited bets; `VInf_bounds`: `0.137538 < V_∞ < 0.137539`. `VnInf_isValueU`: `V(n, ∞)` is the
  value per deal of the game with unlimited bets in which each strategy of the first player uses
  finitely many bet sizes, a model that the paper does not specify.
- `aC_lt`: `V_b < 0.1376` for every `b`. `value_lt_seventh`: the second player can hold the first
  to at most `0.1376 (n(n−1) + 1/4)`, summed over the deals, and to less than `n(n−1)/7` for
  `n ≥ 4`. So the values do not tend to Newman's `1/7`.

#### Theorem 2: the continuous game

- `KNGaps.NewmanContAny.thm_cont_sets` (Theorem 2 as stated, `b` a whole number or `∞`, as an
  element of `ℕ∞`): for every arrangement of the bluffs, given by measurable pairwise disjoint sets
  `B_s ⊆ [0, a]` of measure `β_s` for the allowed bets `s`, the first player's strategy that bluffs
  with `s` on `B_s` and plays as in the theorem above `a` guarantees `1 − u_b` against every
  measurable strategy of the second player, the second player's strategy holds every strategy of
  the first player to `1 − u_b`, and the pair is an equilibrium with the value `1 − u_b`.
  `KNGaps.NewmanContAny.sets_cover`: the union of the sets `B_s` is `[0, a]` up to a null set.
- `KNGaps.NewmanContAny.thm_cont_any'`: the same for every strategy of the first player, pure or
  mixed, that agrees with the theorem above `a` and whose probabilities of bluffing with `s` have
  integral `β_s` over `[0, a]`; `KNGaps.NewmanContAny.bluff_ae` shows that such a strategy bets
  with almost every hand of `[0, a]`, a condition that `KNGaps.NewmanContAny.thm_cont_any` takes as
  a hypothesis. `KNGaps.NewmanContAny.bStar_conditions` (the bluffs on consecutive intervals,
  `KNGaps.NewmanContEq.thm_cont`) and `KNGaps.NewmanContAny.thm_cont_mixed` (every hand of
  `[0, a]` bluffs with `s` with probability `β_s/a`) are examples.
- `KNGaps.NewmanContMain.numbers`, `strategies`: the thresholds and the strategies are those of
  the paper. `KNGaps.NewmanContNum.V_top`: `V_∞ = (4π² − 39)/(4π² − 36)`, from the Basel sum
  (`hasSum_zeta_two`); `KNGaps.NewmanContNum.V_top_bounds`: `0.137538 < V_∞ < 0.137539`;
  `KNGaps.NewmanContNum.hasSum_bet`: the measures `β_s` add up to `a`.
  `KNGaps.NewmanContMain.V_list`: `V_1, …, V_4 = 1/10, 5/41, 67/517, 23/173`; `V_strictMono`,
  `tendsto_V`: `V_b` increases to `V_∞`. `KNGaps.NewmanContMain.Ksum_eq`,
  `KNGaps.NewmanContMain.vonNeumann_crosscheck`: the same value from Theorem 7(b) of the paper of
  Part B.

#### Theorem 4: the periodicity

- `KNGaps.NewmanPeriod.thm_period_general` (`b ≥ 2`): `κ_b(n + L_b) = κ_b(n)` and `κ_b(n) = 0`
  for `n ≡ 0, 1 (mod L_b)`, with `κ_b` defined by the least value of `W_{n,b}` and `L_b` the least
  `L` such that every `L t_s` is whole (`KNGaps.NewmanPeriod.Lb_isLeast`); the shift identity is
  `KNGaps.NewmanPeriod.Wn_shift`. `KNGaps.NewmanPeriodCheck.thm_period_small`:
  `L_2, L_3, L_4 = 41, 517, 173`, `κ_b(n) < 0` otherwise, and `κ_b(n) = κ_b(n')` when
  `n + n' ≡ 1`, checked over one period in the kernel (about 9 seconds).
- `KNGaps.NewmanValuePeriod.thm_period_value`, `thm_period_small_value` (Theorem 4 as stated):
  the same for `κ_b(n) = n(n−1)(V(n, b) − V_b)`, with `V(n, b)` the value per deal, for every
  `n ≥ 2`. `KNGaps.NewmanValuePeriod.aC_eq_cont`: `V_b` is the value `1 − u_b` of the continuous
  game.

#### Theorem 5 and Lemmas 8 to 12: equilibria in pure strategies

- **Theorem 5(a)** (`thm5a`, `b ≥ 2`): `HasPureEquilibrium n b ↔ n = 2 ∨ n ≡ 0 [MOD Nb b] ∨
  n ≡ 1 [MOD Nb b]`.
- **Theorem 5(b)** (`thm5b`, `b ≥ 2`, `n = rN_b` or `rN_b + 1`, `r ≥ 1`, `ν = rN_b`): at the level
  `m = 2u_bν` (`famM`), the second player calls `s` with the `m/(s+2)` highest cards
  (`thr n (lvlC m)`), and the first player bets `s` on the block of cards `[loL s, eL s)` (counted
  from the top), bluffs with the lowest cards, `ν β_s` of them with the bet `s` in any arrangement
  `bl`, and checks with the others (`famOpt`). These are pure strategies, they form an equilibrium,
  and the payoff summed over the deals is `n(n−1) a` with `a = 1 − u_b`. `fam_calls`,
  `fam_value_cards`, `fam_block` and `fam_bluff_cards` show that the numbers of cards are those of
  the theorem: `ν(1 − t_s)` calls, `ν(1 − c)` bets for value, blocks of `ν w_s` cards and `ν a`
  bluffs. `exists_bluff_arrangement` shows that an arrangement exists.
  `KNGaps.NewmanValueReply.thm_pure_b_value`: the value of the game is then `V_b`.
- **Theorem 5(c)** (`thm5c`, `b ≥ 2`): for `n ≥ 3` and `6n ≤ (b+1)(b+2)` there is no equilibrium
  in pure strategies; `Nb_ge` gives `(b+1)(b+2) ≤ 2N_b`.
- The lemmas as the paper states them, in `KNGaps.NewmanValueReply`: `lem_reply` (Lemma 8, with
  `C_s ≤ n`, which the paper takes for granted), `lem_full` (Lemma 9, with `G_b(m)` the sum over
  `k < N` for any `N ≥ m/6`, which contains every non-zero term), `lem_reduce` (Lemma 10, with
  `eqData_iff`: `Newman.EqData` is exactly an equilibrium as in the lemma), `lem_structure`
  (Lemma 11, for `m ≥ 4`, (ii) in the stronger form that no card bets outside `U`, (iii) as
  `EqData_card_le`) and `lem_cases` (Lemma 12, for `m ≥ 4`, with the paper's case split by
  whether every `R_s` is non-empty, `n ≥ N_b` in the first case and `n ≤ 101` in the second).
- The forms that the proof of Theorem 5 uses: `D_thr` and `D_thr_le` (Lemmas 7 and 6 for pure
  strategies of the second player), `equilibrium_of_reply` and `eqData_of_pure` (Lemmas 8 and 10),
  `EqData.used_dvd`, `EqData.bluff_ne`, `EqData.level_le` and `EqData.dvd_of_inR` (Lemma 11),
  `full_or_inL` (Lemma 12), `sum_value_terms` with `Jb_eq_Kb` (Lemma 9) and `one_add_Kb`
  (`1 + K_b = 1/u_b`).

### Differences from the paper

Theorem 5:

- The proof of Theorem 5(a) excludes the levels left by Lemma 12 with a computation in the kernel
  (`feasible_false`, `decide +kernel`, about two seconds) that covers every deck size at once,
  instead of the paper's computation for `n ≤ 101`. At a level `m ≥ 4` the cards with `k ≤ m/2`
  are listed with their best options among checking and the bets `s` with `s + 2 ∣ m` (only those
  bets are used, `EqData.used_dvd`), and the cards with `2k > m` only add a number of bluffs to
  each bet (`EqData.bluff_ne`); `feasible_of_eqData` proves that an equilibrium passes the test.
  The bound `n ≤ 1 + ⌊m/2⌋ + ⌈m/3⌉` of Lemma 11(iii) is proved (`EqData_card_le`) but not needed.
  The bets above `m − 2` are removed by `EqData.restrict`, so the bet limits `2 ≤ b ≤ m − 2`
  suffice.
- Lemmas 11 and 12 are proved for `m ≥ 4` rather than `m ≥ 6`; the levels `m = 4, 5` are then
  among the levels of the computation. The level `m = 3` gives `n ≤ 2` directly
  (`EqData.four_le`), and a lemma that is not in the paper, `EqData.level_le`, gives
  `m ≤ 2(n − 1)` for `m ≥ 4`.
- The form of Lemma 12 that the proof uses splits the cases by whether `s + 2` divides `m` for
  every bet `s ≤ b` (which is what its first case uses) rather than by whether every `R_s` is
  non-empty; the levels of the second case are the same.
- Theorem 5(a) is stated for every `n`; for `n = 0, 1` there are no deals and both sides hold.
- The equilibrium for `n = 2` (`equilibrium_two`) uses the bet 1; the paper does not name the bet.

Theorems 1 and 3:

- Theorem 1 is proved without the minimax theorem: `thm1` gives the least amount to which the
  second player can hold the first, and `KNGaps.NewmanValue.thm_value` gives a strategy of the
  first player that guarantees it, mixing at each card the options that are best against
  `gamM n m` on the two sides of the minimiser.
- Against any strategy the proof of `thm1` bounds the gain of each bet directly from below by the
  terms of `W_{n,b}(m)`, without first replacing the strategy by `γ_C`.
- That `W_{n,b}` attains its minimum on `[0, 3n]` at a rational point is proved from its hinge
  form (`exists_min_hinge`), so the optimal strategy `gamM n m` has rational probabilities.
- The upper bound of Theorem 3(a) is proved without integrals and is sharper than the paper's:
  `n(n−1)V(n, b) ≤ V_b(2n−1)²/4 = V_b(n(n−1) + 1/4)`, instead of `n²V_b + b(b+3)/8`. The proof
  writes `W_{n,b}` in hinge form and bounds each hinge sum by a telescoping quadratic, a discrete
  form of the midpoint inequality for convex functions (`sum_bluff_le`, `sum_value_le`). It then
  uses `Σ_s c_s/q_s = 1/u_b − 1` (`sum_cH_div_qH`), the identity behind Lemma 9.
- The lower bound of Theorem 3(a) is proved without integrals, through an explicit antiderivative
  for the sums of piecewise linear functions. The lower bound of 3(c) embeds the strategy with
  the bets up to `β` into the game with larger bets, instead of using that `V(n, b)` increases
  with `b`. The upper bound of 3(c) is sharper than the paper's and does not need `u < 0.87`.
- `V_b < 0.1376` is proved from the first four terms of the series for `1/u_b` and a telescoping
  bound for the rest, without `π`.

Theorems 2, 4 and 13:

- `κ_b` in `KNGaps.NewmanPeriod.thm_period_general` is defined with the least value of `W_{n,b}`;
  the shift holds for every `n ≥ 0` (`KNGaps.NewmanPeriod.kappa_shift`), and the zeros follow from
  `κ_b(0) = κ_b(1) = 0` instead of Theorem 5(b). The statement for the value, for `n ≥ 2`, follows
  from Theorem 1.
- Theorem 2 is verified for every arrangement of the bluffs that the paper allows, and for mixed
  ones. For `b = ∞` a strategy of the first player is required to have a finite expected bet at
  each hand (`IsStrat1`), which the paper does not state.
- In Theorem 13 the expectation is an iterated integral over the three hands; ties, of
  probability zero, count as losses. The gain of calling is computed for every hand, which covers
  the paper's remarks that it is smaller below `A` and larger above `B`.
- Not covered: the numerical tables other than Table 3, which is verified in Part E, the
  golden-section `b*` of the three-player model, and the searches over pure strategies for finite
  decks with three players.

### What to read

`KuhnLean/Newman/Defs.lean` (the game, `Nb`), `Value.lean` (`Wn`, `gamM`, `brValues` and `thm1`),
`Limits.lean` (Theorem 3(a) upper bound, 3(b), `aC_lt`, `value_lt_seventh`), `Pure.lean`
(Theorem 5), `Family.lean` (the strategies of (b) and their value), and the statements of the
declarations of the table in `KuhnLean/KNGaps/Newman*.lean`. The proof: `Payoff.lean` (the payoff
as gains over checking, best replies), `Threshold.lean` (Lemmas 6 and 7 for pure strategies),
`Reduce.lean` (Lemmas 8 and 10), `Struct.lean` (Lemma 11), `Finite.lean` (the computation),
`Levels.lean` (Lemma 12), `Full.lean` (the levels divisible by every `s + 2`, `K_b`,
`Nb_dvd_iff`), `Periodic.lean` (the first case of Lemma 12); in `KuhnLean/KNGaps/`,
`NewmanValue*.lean` (Theorems 1, 3 and 4 for the value, Lemmas 6 to 12 as stated),
`NewmanCont*.lean` (Theorem 2), `NewmanLimits*.lean` (Theorem 3), `NewmanPeriod*.lean`
(Theorem 4) and `NewmanThree*.lean` (Theorem 13). `CheckValue.lean` (not part of the build)
compares `BR` against `gamM` with `W_{n,b}`, and the least value of `W_{n,b}` with the paper's
program `../sources/newman/newman_check.py`.

## Part E: raises and the questions of von Neumann and Morgenstern

The declarations are in `KuhnLean/VNOpen/` (namespace `VNOpen`). This part covers Chapters 13 and 14
of the paper, on the game with alternating bids and on any number of raises, and its Part IV, "The
questions of von Neumann and Morgenstern" (Chapters 16 to 21). Theorem 62 and Corollary 63
(Chapter 15) are Theorem 8 and Corollary 9 of Part B, and Theorem 77 is Theorem 13 of Part D. The
book is that of von Neumann and Morgenstern, and the supplement that of Gillies, Mayberry and von
Neumann.

### The games

All the games except that of three players are instances `G : HandGame P Q` (`HandGame.lean`): when
the plans `p` and `q` meet, the first player receives `G.fold p q + G.stake p q · sg x y`, where
`sg x y` is `1`, `−1` or `0` as the first player's hand `x` is higher than, lower than or equal to
the second player's hand `y`. A strategy gives a probability vector over the plans for each hand,
measurably for hands uniform on `[0, 1]` (`IsStrat`); `IsMixed n` is a strategy for the hands
`0, …, n − 1`. `G.payC` is the first player's expected payment for independent uniform hands, and
`G.payW w n` the first player's total over all `n²` pairs of hands for `w = wR` (with replacement,
the `S` hands of the book) or over the `n(n − 1)` pairs of different hands for `w = wD` (a deck);
`G.IsEqC` and `G.IsEqW` are equilibria against all strategies.

- `Family.game a b` (Sections 19.14 to 19.16 of the book): the first player bids `a` or `b`, and the
  second sees a high bid or passes; `mix σ` bids high, or sees, with the probability `σ x`, `u` and
  `v` are the cut points, `rho` the first player's good strategy and `footnote` the strategy of the
  footnote in Section 19.16.
- `Raise.game K s`: alternating bids with the stakes `1 = s₀ < s₁ < ⋯ < s_K`, `K ≥ 1`
  (`Raise.Stakes K s`). A plan `(i, c)` makes the player's bets numbered below `i` and calls the
  `i`th if `c` is true; the first player's plans have even `i`, `0` being the check, and the
  second's odd `i`. `d`, `sig`, `a`, `g`, `V`, `t`, `β`, `c` are the numbers of Theorem 58 (`sig` is
  `σ`; `t 0 = β₁`), `strat1C`, `strat2C` its strategies, and `strat1F`, `strat2F` those of Theorem
  75, with the cut points `A`, `Y`, `C`, `T` on `n` hands.
- `Sim.game a b`: simultaneous bids with `S` hands and the actions `Act.high`, `Act.see` (bid low,
  then see) and `Act.pass` (bid low, then pass). `γ a b S ρ i s` is `γ_i^s`, with the formulas
  `S_γ_high`, `S_γ_see` and `S_γ_pass` of Chapter 16. `IsGood` says that a strategy gains at least
  `0` against every strategy, which is the criterion (2.4) of the supplement by `isGood_iff` and an
  equilibrium with itself by `isGood_iff_isEqW`; `IsLargestLoss` says that a number is the largest
  loss and is attained.
- `Bids.game a` (Section 19.13 of the book): simultaneous bids, of which a lower one cannot see a
  higher one. The bids `a : Fin (m + 1) → ℝ` are numbered from `0`, the highest being `a 0`, so that
  the paper's `a_ν` and `z_ν` are `a (ν − 1)` and `z (ν − 1)`. `strat a z` has the thresholds `z`,
  `θ a z` gives the total probabilities of the bids, `mesh a` is `ε`, `thr a` are the thresholds of
  the good strategy, and `IsGood` and `IsGoodW` say that a strategy is good with continuous hands
  and with `S` hands.
- `BC.game s₁ r₁ s₂ r₂`: the first player checks or bets one of two amounts, the second folds, calls
  or raises, and the first then folds or calls; the stakes are `1, s₁, r₁` after the smaller bet and
  `1, s₂, r₂` after the larger. `sizeGame b₁ b₂` raises by the amount of the bet and `potGame b₁ b₂`
  by the size of the pot; `sizeGame 1 2` is the game of Proposition 72.
- `Three`: three players on the deck of the cards `0, …, n − 1` with the bet `b`. `Three.tot1`,
  `tot2` and `tot3` are the totals over the `n(n − 1)(n − 2)` deals, `IsEq` an equilibrium against
  all strategies with values in `[0, 1]`, `betS α β` and `callS γ` the strategies by cut points, and
  `D`, `Q` and `CondT` the numbers and the conditions of Theorem 78.

### The results

The 20 results of these chapters, 57 to 61, 64 to 76, 78 and 79, are all marked with a declaration.
Names outside the table are relative, as in Lean, to the namespace of the preceding name, and to
`VNOpen` at the start of a paragraph or note. A value is stated as a certificate: strategies with
which each player guarantees the value against every strategy of the other. Strategies of the
continuous games are measurable and may randomise, and no minimax theorem is used. In Chapters 16 to
19 the hands are numbered from `0`, so that the paper's hand `s` is the hand `s − 1` in Lean and its
continuous hand `(s − 1/2)/S` is `(k + 1/2)/S` with `k = s − 1`; Chapter 20 and Section 21.2 number
the hands from `0` themselves. Some declarations outside `VNOpen.Main` take the statement of another
result, such as Theorem 58, 69 or 78, as a hypothesis; those in `VNOpen.Main` do not.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Proposition 57 | `oq:prop:family` | `VNOpen.Family.family` | `a > b > 0` and every measurable `σ` with values in `[0, 1]`; the strategy of the footnote `VNOpen.Family.good_footnote`; the value `VNOpen.Family.isValue` |
| Theorem 58 | `oq:thm:raise` | `VNOpen.Main.thm_raise` | every `K ≥ 1` and all stakes `1 = s₀ < s₁ < ⋯ < s_K` |
| Corollary 59 | `oq:cor:limit` | `VNOpen.Main.cor_limit` | every bet size `B > 0` and every number `k` of raises |
| Corollary 60 | `oq:cor:pot` | `VNOpen.Main.cor_pot` | every number `k` of raises; `(2√7 − 5)/3` within `0.000005` of `0.09717` |
| Theorem 61 | `oq:thm:allopt` | `VNOpen.Main.thm_allopt_first` | the first player; the second `VNOpen.Main.thm_allopt_second`; every `K ≥ 1` and all stakes |
| Theorem 64 | `oq:thm:avg` | `VNOpen.Sim.thm_avg` | `a > b > 0`, `S ≥ 1` and `0 ≤ k ≤ S`; also that the largest loss is attained |
| Corollary 65 | `oq:cor:avg` | `VNOpen.Sim.cor_avg_a` | (a), `a > b > 0` and `S ≥ 1`; (b) `VNOpen.Sim.cor_avg_b`; (c) `VNOpen.Sim.cor_avg_c`, for rational `a/b` `VNOpen.Sim.cor_avg_c_rat`, for irrational `a/b` `VNOpen.Sim.cor_avg_c_irr` |
| Theorem 66 | `oq:thm:see` | `VNOpen.Sim.thm_see` | `a > b > 0`, every `S` and `0 < x ≤ 1`; that the hand `R` exists `VNOpen.Sim.exists_lowest_sure` |
| Corollary 67 | `oq:cor:see` | `VNOpen.Sim.cor_see` | `a > b > 0`, `S ≥ 1`, `−1 ≤ ε ≤ 1`, `0 ≤ η < 1` and a good strategy of the catalogue, with the parameters chosen as in the paper |
| Proposition 68 | `oq:prop:scan` | `VNOpen.Sim.prop_scan` | every `S ≥ 1` and all bids with `a/b` one of `3, 2, 3/2, 5/2, 4`; the first statement for all `a > b > 0` `VNOpen.Sim.exists_good_see`; the least periods `VNOpen.Sim.prop_scan_period` |
| Theorem 69 | `oq:thm:transfer` | `VNOpen.HandGame.transfer` | every `HandGame P Q` with finitely many plans; `N > 0` dividing `S > 0` |
| Corollary 70 | `oq:cor:discrete` | `VNOpen.Bids.cor_discrete_a` | (a), strictly decreasing positive bids, thresholds in `[0, 1]` of a good strategy that are multiples of `1/N`, and `N > 0` dividing `S > 0`; (b) `VNOpen.Main.cor_discrete_b`, every `K ≥ 1`, all stakes and every common denominator `N` of the cut points dividing `S > 0` |
| Proposition 71 | `oq:prop:order` | `VNOpen.Bids.prop_order` | strictly decreasing positive bids and the thresholds in `[0, 1]` of a good strategy |
| Proposition 72 | `oq:prop:bc` | `VNOpen.BC.prop_bc` | the bets 1 and 2; for all stakes `1 < s₁ < r₁ ≤ s₂ < r₂` and cut points that solve the equations `VNOpen.BC.isEqC`, `VNOpen.BC.payC_eq_B`; the bets after it `VNOpen.BC.bets_one_three`, `VNOpen.BC.bets_half_two`, `VNOpen.BC.pot_fails` |
| Corollary 73 | `oq:cor:abc` | `VNOpen.Main.cor_abc` | every `S > 0` divisible by 10,988; the total for `S = 10988` `VNOpen.Main.total_10988` |
| Theorem 74 | `oq:thm:without` | `VNOpen.Main.thm_without` | every `K ≥ 1`, all stakes, every common denominator `N > 0` of the cut points and every `ν ≥ 1`; the decks after it `VNOpen.Main.decks`, `VNOpen.Main.decks_succ` |
| Theorem 75 | `oq:thm:finite` | `VNOpen.Main.thm_finite` | every `K ≥ 1`, all stakes, every `n` and all cut points in the order of the theorem; with and without replacement |
| Corollary 76 | `oq:cor:residues` | `VNOpen.Main.cor_residues` | rational stakes; every common denominator `N` of the cut points, in particular the least |
| Theorem 78 | `oq:thm:three` | `VNOpen.Three.thm_three` | `b > 0` and `1 ≤ α < γ < β ≤ n − 1`; callers with different thresholds `VNOpen.Three.thm_three_diff` |
| Corollary 79 | `oq:cor:three` | `VNOpen.Main.cor_three_a` | (a), every `b > 0`; (b) `VNOpen.Main.cor_three_b`, `b = 1, 2, 3, 4`; the example after it `VNOpen.Main.example_two` |

Tables 16 (`oq:tab:scan`), 17 (`oq:tab:ab`) and 20 (`nw:tab:three`) are verified, by
`VNOpen.Sim.prop_scan` with the rows `VNOpen.Sim.scanRows`, by `VNOpen.Bids.table_ab` and by
`VNOpen.Three.table_three`, which also gives the columns `A`, `B` and `C` of Table 21
(`oq:tab:three`). Evaluation in the kernel (`decide +kernel`) is used only for the certificates of
Proposition 68, and `native_decide` is not used.

#### Alternating bids: Proposition 57, Theorems 58 and 61, Corollaries 59 and 60

- `Family.family` (Proposition 57) characterises the second player's good strategies
  (`Family.Good`), which by `good_iff_isEqC` are those that form an equilibrium with `rho`; the
  value `(a − b)b²/(a(a + 3b))` is `isValue` and `value_eq`. `good1_iff` proves that `rho` is the
  first player's only good strategy up to sets of measure zero, which the paper takes from Theorem
  29(c) (Theorem 2(c) of Part B).
- `Main.thm_raise` (Theorem 58) states the order of the cut points, the equilibrium of
  `Raise.strat1C` and `strat2C` against all strategies, and the value `β₁` with its closed form;
  `Main.raise` is the same statement in the form `Raise.RaiseStatement`.
- Corollaries 59 and 60 concern `RaiseCor.limitStakes B` (`s_ℓ = 1 + ℓB`) and `potStakes`
  (`s_ℓ = 3^ℓ`), with the continued fractions `limitG`, `potG` and the values `limitV`. The remarks
  after them are the values with up to three raises (`numbers_limit_one`, `numbers_limit_two`,
  `numbers_pot`) and their limits (`approx_limit_one`, `approx_limit_two`), the factor `−(3 − 2√2)`
  by which the errors shrink (`rate_limit`, `fixed_points`) and its value at `k = 11` for `B = 2`
  (`observed_factor`), and the value for the pot-sized bet and raise by the formula of the published
  solution with one raise (`pot_one_raise`).
- `Main.thm_allopt_first` and `thm_allopt_second` (Theorem 61) characterise the strategies that
  guarantee `β₁`, which by `optimal_first_iff` and `optimal_second_iff` are those that belong to an
  equilibrium. `Raise.OptCond` states the conditions (a) to (c) at the `ℓ`th bet, which the first
  player faces for even `ℓ` and the second for odd `ℓ`.

#### Simultaneous bids: Theorems 64 and 66, Corollaries 65 and 67, Proposition 68

- `Sim.thm_avg` (Theorem 64) and Corollary 65: `averaged a b k` is the averaged strategy with the
  cut `k`, and `avgLoss`, `avgD`, `avgJ`, `avgKappa`, `avgFrac`, `avgMinLoss` and `avgPhi` are
  `ℓ(k)`, `D`, `J`, `κ`, `f`, `min_k ℓ(k)` and `Φ`.
- `Sim.thm_see` (Theorem 66): `ρ'` is the paper's `ρ̄`, `IsDerived S ρ' s x ρ` says that `ρ` arises
  from `ρ'` by moving the probability `x` from the high bid to bidding low and seeing at the hand
  `s`, and `seeX` is `X(ρ̄)`. In `cor_see` (Corollary 67) `catalogue a b P Q ε η` is the strategy
  (6.5) of Part I of the supplement, `seeU` and `seeY` are `U` and `Y`, and the hypothesis `hconv`
  is the paper's choice that the hand `P` bids high with positive probability when `P ≥ 1`.
- The facts quoted from Part I of the supplement are proved from (2.4): (4.1) to (4.3), (5.4), (8.3)
  with equality and the formula for `u^{P+Q+1}` (`Sim.good_see`, `Sim.SeeAux.step_sure`,
  `cat_indiff`, `cat_U`), the completeness of the catalogue (`Sim.exists_catalogue`), and (8.3) and
  (8.4) for its good strategies (`isGood_catalogue_iff`). With Theorem 66 they give every good
  strategy (`isGood_iff_catalogue`); `cor_see_cases` gives an example of each case of Corollary 67.
- `Sim.prop_scan` (Proposition 68, Table 16) states the largest probability of bidding low and then
  seeing as an `IsGreatest`, and `Sim.largestSee_eq` that `largestSee` takes the values of the table
  from `S = 2` on; a good strategy and weights of the dual linear programme are checked once for
  each residue class of `S` modulo the period. `exists_good_see` derives the strict complementarity
  used in the paper's proof from a theorem of the alternative (`Sim.ScanAux.strict_complementarity`,
  `farkas`).

#### Discrete hands: Theorem 69, Corollaries 70 and 73, Propositions 71 and 72

- `HandGame.transfer` (Theorem 69): `IsStep N ξ` says that `ξ` is constant on each interval
  `[k/N, (k + 1)/N)`, and `sample S ξ` gives the hand `k` the behaviour of the hands in
  `[k/S, (k + 1)/S)`; `TransferAux.exists_step_equilibrium` is an example in which the hypotheses
  hold with a strategy that is not constant.
- Corollary 70: (a) is `Bids.cor_discrete_a`, with `cor_discrete_a_of_transfer` from Theorem 69 and
  `cor_discrete_a_rational` for rational bids; (b) is `Main.cor_discrete_b`, with
  `Raise.cor_discrete_b_of_transfer` from Theorem 69. `Bids.good_strategy` is the good strategy of
  Part II of the supplement: its thresholds `thr a` lie in `(0, 1)` and are rational if the bids
  are, every good strategy agrees with it at almost every hand, and no other thresholds give a good
  strategy. `thr_two` is the case of two bids, `table_ab` is Table 17, and `example_321` applies (a)
  to the bids 3, 2, 1 for every multiple `S` of 45.
- `Bids.prop_order` (Proposition 71) uses (3.8.1), (3.7.4) and (4.2.4) of Part II of the supplement,
  proved as `order_iff`, `sum_θ_eq` and `two_mul_aθ`.
- `BC.prop_bc` (Proposition 72) has the cut points `cuts12` and the strategies `strat1`, `strat2`,
  and the value is the measure of the first player's bluffs (`volume_bluffs`). The other bets are
  `bets_one_three`, `bets_half_two`, `pot_fails` and `pot_one_five`; by `not_isEqC` the form is
  never an equilibrium when the stake after the larger bet is below that after a raise of the
  smaller. `Main.cor_abc` (Corollary 73) follows from Theorem 69, and `total_10988` gives the total
  12,152,728 over the deals of 10,988 hands.

#### Finitely many hands with raises: Theorems 74 and 75, Corollary 76

- `Main.thm_finite` (Theorem 75): `Raise.Order` is the order of the cut points, with the paper's
  conventions `Y_{K+1} = C_K` and `T_{K+1} = n`, and `Cond`, `T0`, `zeta` and `totalR` are the
  conditions, `T₀`, `ζ_ℓ` and the total; `finite_deck_example` (the stakes 1, 3, 9 and 31 cards)
  meets them. The recursion of the proof is `fin_rec`, and the remark after the proof is
  `remark_solve`, `remark_affine` and `remark_determined`.
- `Main.thm_without` (Theorem 74): `Raise.Multiples K s N` says that `β₁`, `c_ℓ − β_{ℓ+1}`, `c_ℓ`
  and `t_ℓ` are multiples of `1/N`, and the strategies are `deck1`, `deck2` on `νN` cards and
  `deckSucc1`, `deckSucc2` on `νN + 1` cards. For the game of Proposition 72, `Main.decks`,
  `decks_succ` and `decks_totals` give the decks of `10988ν` and `10988ν + 1` cards and the totals
  12,151,622 and 12,153,834 on 10,988 and 10,989 cards.
- `Main.cor_residues` (Corollary 76): `Raise.GoodR` and `GoodD` say that strategies of the form of
  Theorem 75 form an equilibrium with `n` hands, with and without replacement. The parts are
  `exists_least_denominator`, `cor_residues_shift`, `cor_residues_bijection` and
  `cor_residues_classes`, and the bounds behind `n₀` are `Raise.ResAux.energy_le` and `cuts_close`.

#### Three players: Theorem 78 and Corollary 79

- `Three.thm_three` (Theorem 78) states, as `ThreeStatement`, that the strategies form an
  equilibrium if and only if `CondT` holds, together with the first player's total; `total_three` is
  this total for all cut points `α ≤ β ≤ n` and `γ ≤ n`. `example_three` (26 cards, `b = 1`) and
  `example_three_diff` (16 cards, `b = 3/5`, callers with different thresholds) show that both parts
  apply.
- `Main.cor_three_a` (Corollary 79(a)): `Af b C`, `Bf C` and `V3 b A B C` in `KNGaps.NewmanThree`
  are the thresholds `A`, `B` and the payoff `V₃(b)` of the continuous model of Part D, and the
  limits are taken along the infinite set `I`; `Main.cor_three_a_unif` is a form uniform over all
  equilibria by cut points.
- `Main.cor_three_b` (Corollary 79(b)) follows from `Three.infinite_of_inR`: for `b > 0`, cut points
  on `n₁` cards whose deviations from `n₁(A, B, C)` lie in the parallelepiped `R`
  (`Three.CorAux.InR`) give equilibria for infinitely many `n`. For `b = 1, 2, 3, 4` such decks, of
  38, 29, 50 and 101 cards, are `Three.CorAux.condT_start` with `inR_one` to `inR_four`.
  `Main.example_two` and `Three.example_two_start` are the example after the corollary.

### Differences from the paper

No statement was found false. The following are imprecisions or places where the proof differs.

- Theorem 61: in `Raise.OptCond` the probabilities in (a) and (b) are those of reaching the bet and
  then calling it or making the next one (the realisation weights `bet1`, `call1`, `bet2`, `call2`);
  the paper's `κ(y)` is conditional on reaching the bet, and that form is
  `Main.thm_allopt_first_given` and `thm_allopt_second_given` (`Raise.OptCondGiven`).
- Corollary 70(a) is proved directly and (b) from Theorem 75, and both also from Theorem 69, as in
  the paper; the results of Part II of the supplement that the paper quotes are proved.
- Proposition 72, which the paper checks by a program at the cut points and the midpoints between
  them, is proved for all stakes `1 < s₁ < r₁ ≤ s₂ < r₂` and all cut points in its order that solve
  its twelve equations of indifference (`BC.Cuts.Solves`). The failure with raises of the size of
  the pot is proved for all bets `b₁, b₂ > 0` with `b₂ < 2 + 3b₁`, which include 1 and 2, 1 and 3,
  and 1/2 and 2, and for all cut points of each player in the order of the proposition, some
  inequalities weak, in any order relative to the other player's (`BC.pot_fails`). For the bets 1
  and 5 the form does give an equilibrium, with the value `2288/24779` (`BC.pot_one_five`), which
  the paper does not mention.
- The totals after Corollary 73 and Theorem 74, which the paper obtains by program, are proved.
  Theorem 74 is derived from Theorem 75, the cut points being `νN` times those of Theorem 58, with
  `T₀ = A` (`A + 1` on `νN + 1` cards) and `ζ_ℓ = T_ℓ`; the paper proves it directly. Corollary 76
  holds for every common denominator of the cut points of Theorem 58, not only for the least.
- Corollary 79: (a) assumes that `C` is the root of the equation of the continuous model in
  `(√(b/(b + 3)), 1)`, which is unique (`KNGaps.NewmanThree.root_unique`). In (b) the starting
  decks, which the paper finds by program, are checked in Lean, and Dirichlet's theorem, which the
  paper's proof uses, is replaced by recurrence in `(ℝ/ℤ)³` (`VNOpen.Three.CorAux.exists_rec`).
- Not formalised: the cut points of the example after Theorem 58 other than the value
  `β₁ = 169/1683` (`RaiseCor.numbers_limit_two`); the agreement with the published solution with one
  raise, except for the pot-sized bet and raise, and with Theorem 62 for `K = 2`; the remarks on
  uniqueness and oscillation after Corollary 70; the search for callers with different thresholds
  after Corollary 79; Tables 15, 18 and 19 and the other columns of Table 21; and the comparisons
  with exact computation and with linear programmes, which rest on the programs.

### What to read

- [`KuhnLean/VNOpen/Main.lean`](KuhnLean/VNOpen/Main.lean): the results without hypotheses, with a
  table of the labels and the declarations in its header.
- `HandGame.lean` and `RaiseDefs.lean`, with `Raise.OptCond` at the top of `AllOptA.lean`; for the
  other games `Family.lean`, `SimDefs.lean`, the tops of `BidsA.lean` and `BC.lean`, and
  `ThreeDefs.lean`, with the continuous three-player model in `KNGaps/NewmanThree.lean` (Part D).

| File | Contents |
|---|---|
| `HandGame.lean`, `Transfer.lean` | Games of two hands, strategies, payments and equilibria; Theorem 69 |
| `Family.lean` | Proposition 57, the strategy of the footnote, the first player's good strategy and the value |
| `RaiseDefs.lean`, `RaiseGainDefs.lean`, `RaiseGain.lean`, `RaiseIdent.lean`, `RaiseThmA.lean`, `RaiseThm.lean` | The game with raises, the cut points and the strategies of Theorems 58 and 75, the gains of neighbouring plans, the identities and the order of the cut points, best replies and Theorem 58 |
| `RaiseCor.lean`, `RaiseCorRate.lean` | Corollaries 59 and 60 and the remarks after them |
| `AllOptA.lean`, `AllOptB.lean`, `AllOptC.lean`, `AllOpt.lean` | Theorem 61 |
| `SimDefs.lean`, `AvgA.lean`, `Avg.lean` | Simultaneous bids with `S` hands and the criterion (2.4); Theorem 64 and Corollary 65 |
| `See.lean`, `SeeB.lean`, `ScanA.lean`, `Scan.lean`, `ScanB.lean` | Theorem 66, Corollary 67 and the facts quoted from Part I of the supplement; Proposition 68 and Table 16 |
| `BidsA.lean`, `Bids.lean` | Several bids, the good strategy, Corollary 70(a), Proposition 71 and Table 17 |
| `BC.lean`, `BCB.lean`, `BCC.lean` | Proposition 72 and the bets after it, Corollary 73, the decks after Theorem 74 |
| `FiniteGain.lean`, `FiniteRepl.lean`, `FiniteDeckA.lean`, `FiniteDeckB.lean`, `FiniteDeckC.lean`, `FiniteDeck.lean` | Theorem 75 with and without replacement |
| `Without.lean`, `Residues.lean` | Theorem 74 and Corollary 70(b); the remark after Theorem 75 and Corollary 76 |
| `ThreeDefs.lean`, `Three.lean`, `ThreeCor.lean` | Three players, Theorem 78, Corollary 79, Table 20 and the example after the corollary |
| `Main.lean` | The results without hypotheses |

## Checking the proofs

The proofs are checked with Lean `v4.37.0-rc1` and Mathlib at commit `31ce06ea`, fixed by
`lean-toolchain` and `lake-manifest.json`. Install Lean with
[elan](https://github.com/leanprover/elan), then, in this folder:

```bash
lake exe cache get        # download the compiled Mathlib
lake build                # checks every proof
lake env lean Verify.lean # prints the statements and the axioms used
```

`Verify.lean` prints the statements of the 97 declarations that the paper names, in the order in
which it names them, and the axioms that these and 456 further declarations of these files depend
on. Every line of axioms reads `[propext, Classical.choice, Quot.sound]`, the standard axioms of
Lean and Mathlib, or, for `VonNeumann.FirstPure.nStar_small`, `[propext]` alone. No line shows
`sorryAx`, and no proof uses `native_decide`.

The library keeps the name `KuhnLean` of the formalisation from which these files are taken; it
holds the 148 files of it that this paper needs.

Ten of these files, the nine files `Check*.lean` of `KuhnLean/VonNeumann/` and
`KuhnLean/Newman/CheckValue.lean`, are not part of the build: they are run by hand, as the parts
say. Three of them check statements of Part A by brute force:

`lake env lean KuhnLean/VonNeumann/Check.lean` (about two minutes) compares the statements of Part A
with a brute-force search over all pairs of pure strategies, using the same `payoff` function, for
`n ≤ 6` and the bets 1–5, 1/2, 3/2, 2/3 and 5/2.

`lake env lean KuhnLean/VonNeumann/CheckValue.lean` (about 20 seconds) checks, for small `n` and the
same bets, that `bestReply` is the maximum over all pure replies, Lemmas 20 and 21, that the least
value of `U_n` is attained at a break point, the shift identity, the periodicity of `κ` and
`κ(0) = κ(1) = 0`. Its last line prints `min U_n / (n(n−1))`.

`lake env lean KuhnLean/VonNeumann/CheckOptimal.lean` (about six minutes) finds every optimal pure
strategy of the first player by brute force, for `n ≤ 14` and the same bets. It then checks Theorem
2(a), the uniqueness and value of Theorem 2(c), and Corollary 3.
