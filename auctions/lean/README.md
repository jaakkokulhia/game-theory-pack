# Discrete first-price and all-pay auctions: the Lean formalisation

This folder is a Lean 4 project with the proofs of the results of the paper *Equilibria of Discrete
First-Price and All-Pay Auctions and Their Continuous Benchmarks*: every numbered result except
Remark 18, which explains a result heuristically. The declarations are in `KuhnLean/Auctions/`
(namespace `Auctions.<File>`). The paper marks every verified result with the name of its
declaration and lists these results, with their declarations, before its references. The numbers in
this file are those of the paper, which numbers its results in one sequence.

## The auctions

Values and bids lie in `X = {0, …, x}` (`Fin (x + 1)`), and `S = x + 1`; each bidder's value is
uniform on `X`, independently of the others. In the first-price auction with three bidders
(`FirstPrice*`) the highest bid wins and its bidder pays it; equal highest bids are broken at
random. A symmetric pure equilibrium is a bidding function `β : X → X` such that every value
makes a best bid when the two rivals bid according to `β`. In the all-pay auction with two
bidders both bidders pay their bids and the higher bid wins the object; equal bids are broken at
random (rule `R`) or lost by both bidders (rule `N`). Its pure equilibria, not necessarily
symmetric, are pairs of bidding functions (`AllPay*`); its symmetric equilibria in behavioural
strategies, `σ v b` being the probability that the value `v` bids `b`, are the subject of the
third part of the paper (`Mixed*`, `Bench*`). Expected payoffs are exact rationals: sums over the
profiles of values of the rivals, divided by `S^{n−1}` for `n` bidders.

## The results

The paper numbers its theorems, lemmas, propositions and remarks in one sequence. Of its 20
numbered results, 19 are marked with a declaration; Remark 18, which explains the logarithmic
term heuristically, is not. Names in the notes are in `Auctions` and are relative to the file of
the declaration where no file is given.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Lemma 1 | `fp:lem:win` | `Auctions.FirstPrice.expPayoff_eq` | the first sentence `FirstPrice.winProbability_eq`; the two consequences after the lemma `FirstPriceBlocks.Q_mono`, `Q_of_cnt_zero` |
| Theorem 2 | `fp:thm:main` | `Auctions.FirstPriceThm.theorem_2` | every `x`; `x = 3` by evaluation in the kernel (`FirstPriceThm.strict_three`, `numbers_three`), every other `x` by the general proof |
| Proposition 3 | `fp:prop:dom` | `Auctions.FirstPriceDom.undominated_iff` | mixtures of bids with rational weights; the sentence before it `FirstPriceDom.isSymEq_undominated` |
| Lemma 4 | `fp:lem:basic` | `Auctions.FirstPriceBlocks.basic` | (a) to (d); also `basic_a` to `basic_d` |
| Lemma 5 | `fp:lem:four` | `Auctions.FirstPriceBlocks.four` | |
| Lemma 6 | `fp:lem:jump` | `Auctions.FirstPriceBlocks.jump` | |
| Lemma 7 | `fp:lem:pattern` | `Auctions.FirstPriceBlocks.pattern_a` | (a); (b) `pattern_b`, (c) `pattern_c`; there is no combined declaration |
| Lemma 8 | `fp:lem:strict` | `Auctions.FirstPriceThm.strict` | |
| Theorem 9 | `ap:thm:random` | `Auctions.AllPay.theorem9` | `x ≤ 8` by a search evaluated in the kernel (`AllPaySmall`), sound by `AllPaySearch.search_sound`; `x ≥ 9` by the general proof (`AllPayLarge`) |
| Theorem 10 | `ap:thm:lost` | `Auctions.AllPay.theorem10` | as Theorem 9 |
| Lemma 11 | `ap:lem:basic` | `Auctions.AllPayModel.lem_basic` | (a) to (d) |
| Lemma 12 | `ap:lem:lost` | `Auctions.AllPayModel.lem_lost` | |
| Lemma 13 | `ap:lem:top` | `Auctions.AllPayModel.lem_top` | |
| Lemma 14 | `mx:lem:sorted` | `Auctions.MixedSorted.lemma14_a` | (a); (b), (c), (d) `lemma14_b`, `lemma14_c`, `lemma14_d`; there is no combined declaration; either tie rule, probabilities in any linearly ordered field |
| Lemma 15 | `mx:lem:phi` | `Auctions.MixedPhi.lemma15` | (a) to (d) `lemma15_a` to `lemma15_d`, over `ℝ` `lemma15_real`; `φ` is defined by the formula of (d) (`MixedDefs.phi`), and `lemma15` proves that it is the least element |
| Theorem 16 | `mx:thm:eq` | `Auctions.MixedEq.thm16_all` | strategies with rational entries; with real entries `MixedReal.thm16_real` |
| Theorem 17 | `mx:thm:cont` | `Auctions.Bench.thm_cont` | (c) for every `x ≥ 2` by the general argument; explicit constants for the terms `O(1)` of (d), and the forms with `O(1)` `thm_cont_T_isBigO`, `thm_cont_E_isBigO`, `thm_cont_Pi_isBigO`; for every symmetric equilibrium of the model of Lemma 14 `BenchBridge.thm_cont_d_isSymEq` |
| Remark 18 | `mx:rem:source` | not marked | a heuristic explanation |
| Remark 19 | `mx:rem:rounded` | `Auctions.MixedRemarks.rem19_no_pure` | `rem19_rounded`, `rem19_sqrt` (real entries), `rem19_H0`; the comparison with Theorem 17(a) `Bench.thm_cont_a` |
| Remark 20 | `mx:rem:random` | `Auctions.MixedRemarks.rem20_not_unique` | `rem20_two_bids`, `rem20_family` (rational `p`), `rem20_ends`; the search over supports `rem20_unique_01`, `rem20_not_unique_3`, `rem20_not_unique_4` |

Evaluation in the kernel (`decide +kernel`) is used only for the case `x = 3` of Theorem 2 and
for the all-pay auction in pure strategies with `x ≤ 8`; `native_decide` is not used.

### The first-price auction with three bidders

- `FirstPrice.winProbability_eq`, `expPayoff_eq` (Lemma 1): the bid `b` wins with probability
  `Q(b)/(3S²)`, and the expected payoff is `U(v, b)/(3S²)`; `FirstPrice.isSymEq_iff` and
  `isStrictSymEq_iff` restate (strict) symmetric pure equilibria in terms of `U`.
- `FirstPriceBlocks.basic`, `four`, `jump`, `pattern_a`, `pattern_b`, `pattern_c` (Lemmas 4 to 7);
  `FirstPriceThm.strict` (Lemma 8, with `Q_floor_even` and `Q_floor_odd` for the equation of
  `Q`), and `FirstPriceThm.theorem_2` (Theorem 2).
- `FirstPriceDom.undominated_iff` (Proposition 3) and `isSymEq_undominated`.
- The section on other numbers of bidders and asymmetric equilibria, the claims that the paper
  states as proved (`FirstPriceRelated`): the winning probability with `n` bidders
  (`winProbabilityN_eq`, with `winProbabilityN_two` for `n = 3`), that it does not decrease with
  the bid (`winProbabilityN_mono`), parts (a), (b) and (d) of Lemma 4 with `n` bidders (`basicN`),
  the bidding functions in undominated bids (`undominated_fun_iff`), and, for three bidders, that
  every pure equilibrium in undominated strategies has nondecreasing bidding functions
  (`asym_mono`). The searches of that section and Table 1 rest on the programs.

### Pure equilibria of the all-pay auction

- `AllPayModel.exPay_eq`, `diffR`, `diffN`: the expected payoff and its differences;
  `AllPayModel.lem_basic`, `lem_lost`, `lem_top` (Lemmas 11 to 13).
- `AllPay.theorem9` and `AllPay.theorem10` (Theorems 9 and 10), with their parts
  `random_exists_iff`, `random_props`, `random_eight`, `random_eight_unique`, `lost_exists_iff`,
  `lost_symm_exists_iff`, `lost_props`, `lost_props_four`, `lost_valueBid`, `lost_eight_two` and
  `lost_eight`. For `x ≥ 9`: `AllPayLarge.noEq_R`, `noEq_N` and `nine_iff`. For `x ≤ 8`: the
  search of `AllPaySearch` over the bidding functions allowed by Lemmas 11 and 12, proved to find
  every pure equilibrium (`search_sound`, `searchSym_sound`) and evaluated in the kernel
  (`AllPaySmall.eq_R8`, `eq_N8`, `noEq_R6`, `noEq_R7`, `noEq_N6`, `noEq_N7`, `noSymEq_N3`,
  `noSymEq_N4`, `noSymEq_N5`).
- The remarks of this part: `AllPay.isBestReply_iff_exAnte`, `lost_exists_iff_bidBelow`,
  `bids_consecutive`, `bounds_sharp`, and item 4 of the computations on the pure equilibria for
  every `x` (`lowBids_R_iff`, `lowBids_N_iff`).
- Tables 2 and 3: `AllPayTable.table_R`, `table_N`, `counts_R`, `counts_N` and
  `table_counts_detail`; the 4862 candidate functions for `x = 8`: `AllPayTable.card_cand8`.

### The symmetric equilibrium of the all-pay auction

- `MixedModel.expPay_eq` (the expected payoff); `MixedSorted.lemma14_a` to `lemma14_d`
  (Lemma 14) and `eq_sorted`; `MixedPhi.lemma15`, `lemma15_a` to `lemma15_d` and `lemma15_real`
  (Lemma 15).
- `MixedEq.thm16_all` (Theorem 16), with `MixedEq.existence`, `thm16`, `thm16_existsUnique`,
  `MixedRec.thm16_i`, `thm16_ii`, `MixedEq.thm16_iii_a`, `thm16_iii_b` and `thm16_iv`;
  `MixedReal.thm16_real` and `thm16_existsUnique_real` for real entries. The columns
  `H(0), …, H(T)` and `T` of Table 4 are `MixedTable.table_H` and `table_T`, and the example for
  `x = 3` after the theorem is `MixedTable.example3`.
- `Bench.thm_cont` (Theorem 17), with `thm_cont_a`, `thm_cont_b`, `thm_cont_c`, `thm_cont_E`,
  `thm_cont_Pi` and `thm_cont_top`: for every `x ≥ 2`, `E − x/6 − ¼ ln x` lies between `−13/3` and
  `25/9`, and `Π − x/6 + ¼ ln x` between `−71/18` and `14/3`. The inequality on the bids in the
  text after the theorem is `Bench.bid_vs_continuous`. `BenchBridge.thm_cont_d_isSymEq` states (d)
  for every symmetric equilibrium of the model of Lemma 14.
- Remarks 19 and 20: the declarations of the table, in `MixedRemarks.lean`.

## Differences from the paper

No statement was found false. The following are imprecisions or places where the proof differs.

- Mixed strategies, and the mixtures of bids in Proposition 3, have rational entries; Lemma 14
  holds in any linearly ordered field, and Theorem 16 is also verified with real entries.
- In Lemma 15, `φ(a)` is defined by the formula of (d), and that it is the least element of the
  set of the lemma is proved.
- Theorem 17(c) is proved for every `x ≥ 2` without computation; the paper reads the cases
  `2 ≤ x ≤ 9` off the numbers of the equilibrium. The terms `O(1)` of (d) are bounded by explicit
  constants.
- The inequality on the bids after Theorem 17 does not need the paper's assumption `v ≥ 1`.
- Not formalised: Table 1, the column `E` of Table 4, the searches for other numbers of bidders
  and for asymmetric equilibria, the differences reported after Theorem 17, and the continuous
  benchmarks, which the paper quotes.

## What to read

`KuhnLean/Auctions/FirstPrice.lean` (the first-price auction and Lemma 1),
`FirstPriceBlocks.lean` (Lemmas 4 to 7), `FirstPriceThm.lean` (Lemma 8 and Theorem 2),
`FirstPriceDom.lean` (Proposition 3) and `FirstPriceRelated.lean` (other numbers of bidders);
`AllPayModel.lean` (the all-pay auction and Lemmas 11 to 13), `AllPaySearch.lean` and
`AllPaySmall.lean` (`x ≤ 8`), `AllPayLarge.lean` (`x ≥ 9`), `AllPay.lean` (Theorems 9 and 10 and
the remarks) and `AllPayTable.lean` (Tables 2 and 3); `MixedModel.lean` and `MixedDefs.lean`
(behavioural strategies and the recursion), `MixedSorted.lean` (Lemma 14), `MixedPhi.lean`
(Lemma 15), `MixedRec.lean`, `MixedEq.lean` and `MixedReal.lean` (Theorem 16),
`MixedRemarks.lean` (Remarks 19 and 20), `MixedTable.lean` (Table 4), and `BenchModel.lean`,
`BenchBasic.lean`, `BenchBounds.lean`, `Bench.lean` and `BenchBridge.lean` (Theorem 17).

## Checking the proofs

The proofs are checked with Lean `v4.37.0-rc1` and Mathlib at commit `31ce06ea`, fixed by
`lean-toolchain` and `lake-manifest.json`. Install Lean with
[elan](https://github.com/leanprover/elan), then, in this folder:

```bash
lake exe cache get        # download the compiled Mathlib
lake build                # checks every proof
lake env lean Verify.lean # prints the statements and the axioms used
```

`Verify.lean` prints the statements of the 19 declarations that the paper names, in the order in
which it names them, and the axioms that these and 110 further declarations of these files depend
on. Every line of axioms reads `[propext, Classical.choice, Quot.sound]`, the standard axioms of
Lean and Mathlib, or, for `Auctions.AllPayTable.table_counts_detail`, `[propext, Classical.choice]`.
No line shows `sorryAx`, and no proof uses `native_decide`.

The library keeps the name `KuhnLean` of the formalisation from which these files are taken; it
holds the 25 files of it that this paper needs.
